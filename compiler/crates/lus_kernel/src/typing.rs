//! Typing: one rule for each variant of the core's `Term`, and the check of
//! each global, type former and constructor of the signature. Every subterm
//! is checked before the term that holds it, and "is a type" means its type
//! is a `Sort`. Typing counts no uses; the uses are checked apart, by the
//! class of each type. Typing does check what is written about classes: a
//! mark at the head of a binder's type, a type given for `c Type`, and the
//! class written in front of a `type` (`lang.md` 1.2, 1.3, 2.4).
//!
//! Typing does say what each position is, and the context carries it down the
//! walk: a type, the argument of an erased binder, the motive of a `match` and
//! the goal of a hole are erased, and what a binder held `tracked` is given is
//! tracked (`lang.md` 1.1, 1.3). It says which calls are terms, and refuses a
//! call that is none where no code is (rule 6 of 1.3).

use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_term::check::{CheckCode, CheckError, Datum, Kind};
use lus_term::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, Lvl, MatchId};
use lus_term::ids::{Origin, TelescopeId, TermId, TypeConId};
use lus_term::integer::{IntegerType, Sign, Width};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::Written;
use lus_term::term::{Binder, FixKind, Form, PiClass, Range, SortClass, Term, Unfold};

use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf, whnf_term};
use crate::fx::{FxMap, FxSet};
use crate::level::Level;
use crate::matching;
use crate::strict;
use crate::value::Few;
use crate::value::few;
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{
    Kernel, Refusal, Why, action, arith, cells, class, ending, formation, forms, integers,
};

/// One local in scope: its type, and its value when it is defined, as a
/// `let` is or as a `match` defines the variables its unification bound
/// (`lang.md` 2.6). A local has the class of its type, so it carries none.
///
/// # Invariants
///
/// `definition`, when it is there, is a value of the type `ty` in the context
/// the local is pushed to.
#[derive(Clone, Debug)]
pub struct Local {
    /// The type of the local.
    pub ty: Value,
    /// Its value, when it is defined.
    pub definition: Option<Value>,
}

/// Whether a position runs, is tracked or is erased (`lang.md` 1.1). A type,
/// the argument of an erased binder, the motive of a `match`, the goal of a
/// hole are erased; what a binder held `tracked` is given is tracked, and so
/// is the body of a tracked function; the rest is as the position around it
/// is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Position {
    /// What runs.
    #[default]
    Runtime,
    /// What is counted and is not in the program.
    Tracked,
    /// What only the checker sees.
    Erased,
}

/// How a local stands to the rule of closed terms (`lang.md` 2.15): whether
/// it is a runtime variable, which the argument of a key may not mention.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Closedness {
    /// By the class of its type: a runtime variable unless the type is of
    /// class `ghost`. A parameter, a loop state.
    ByType,
    /// Never a runtime variable: a binder written `ghost`, or the name a local
    /// function calls itself by, which is a code address.
    Closed,
    /// A key: never a runtime variable, and a value form at each instance,
    /// so another key may be given it (`lang.md` 2.15).
    Key,
    /// A binder its function's type calls through: a runtime variable, and
    /// a function value whose calls are terms, which every call of the
    /// function gives what may stand in that type (rule 6 of `lang.md` 1.3).
    Called,
    /// Closed when this term, read among the locals below this level, is: a
    /// binding of that value, which is transparent (`lang.md` 2.7), or a name
    /// a pattern binds from that scrutinee.
    As(TermId, Lvl),
}

/// One local in scope, with how the walk stands to it.
#[derive(Clone, Debug)]
struct Entry {
    local: Local,
    /// How the local stands to the rule of closed terms.
    closedness: Closedness,
    /// Whether a branch of an enclosing `match` gave the local its
    /// definition.
    refined: bool,
    /// Whether the local is held at `ghost` though its type may be in the
    /// program: a binding written `ghost`, a name a pattern binds from a field
    /// that is erased or in an erased position (`lang.md` 1.2, 2.10). A value
    /// it names is no value in hand.
    zero: bool,
    /// Whether the local is held `tracked`: a binder written `tracked` of a
    /// function that runs, a binder of a tracked function declared `linear`, or
    /// a name a pattern binds from such a value (`lang.md` 1.2, 2.4). It is
    /// out of the program, so it is no variable of it (2.15), and a value it
    /// names is no value in hand.
    tracked: bool,
    /// Whether the local is the name of a loop that is no action, in the
    /// body of that loop: a known function (`lang.md` 2.14, rule 6 of 1.3).
    names_loop: bool,
}

/// How many entries a chunk of [`Entries`] holds.
const CHUNK: usize = 8;

/// The entries of a context, the first bound first, that the contexts made
/// from one another share. A context is pushed once for each binder it goes
/// under, and the walk changes its position at every erased argument, so a
/// copy of the whole list there would make a body of `n` bindings cost `n`
/// squared. The first entries are in full chunks, read by their place; the
/// fewer than [`CHUNK`] after them are a list from the last one, so a push
/// is one link and copies no entry until the list fills a chunk. A change
/// of one entry copies its chunk and the list of chunks, or the links from
/// the last one down to it. A context that only changes its position
/// shares both.
#[derive(Clone, Debug, Default)]
struct Entries {
    chunks: Rc<Vec<Rc<Vec<Entry>>>>,
    /// The entries after the chunks, the last first.
    tail: Option<Rc<Link>>,
    len: usize,
}

/// One entry after the chunks, and the ones before it there.
#[derive(Clone, Debug)]
struct Link {
    entry: Entry,
    before: Option<Rc<Link>>,
}

impl Entries {
    /// How many entries the chunks hold.
    fn chunked(&self) -> usize {
        self.chunks.len().saturating_mul(CHUNK)
    }

    fn get(&self, at: usize) -> Option<&Entry> {
        if at < self.chunked() {
            return self.chunks.get(at / CHUNK)?.get(at % CHUNK);
        }
        let mut steps = self.len.checked_sub(at.checked_add(1)?)?;
        let mut link = self.tail.as_deref()?;
        while steps > 0 {
            link = link.before.as_deref()?;
            steps -= 1;
        }
        Some(&link.entry)
    }

    /// The entry at `at`, to change in this list alone.
    fn get_mut(&mut self, at: usize) -> Option<&mut Entry> {
        if at < self.chunked() {
            let chunks = Rc::make_mut(&mut self.chunks);
            return Rc::make_mut(chunks.get_mut(at / CHUNK)?).get_mut(at % CHUNK);
        }
        let mut steps = self.len.checked_sub(at.checked_add(1)?)?;
        let mut link = Rc::make_mut(self.tail.as_mut()?);
        while steps > 0 {
            link = Rc::make_mut(link.before.as_mut()?);
            steps -= 1;
        }
        Some(&mut link.entry)
    }

    fn last_mut(&mut self) -> Option<&mut Entry> {
        let last = self.len.checked_sub(1)?;
        self.get_mut(last)
    }

    /// These entries and `entry` after them. The entry that fills a chunk
    /// moves the list into one, made at its full size.
    fn pushed(&self, entry: Entry) -> Self {
        let len = self.len.saturating_add(1);
        if len - self.chunked() < CHUNK {
            return Entries {
                chunks: Rc::clone(&self.chunks),
                tail: Some(Rc::new(Link {
                    entry,
                    before: self.tail.clone(),
                })),
                len,
            };
        }
        let mut chunk = Vec::with_capacity(CHUNK);
        chunk.extend(self.tail_entries().cloned());
        chunk.push(entry);
        let mut chunks = Vec::with_capacity(self.chunks.len().saturating_add(1));
        chunks.extend_from_slice(&self.chunks);
        chunks.push(Rc::new(chunk));
        Entries {
            chunks: Rc::new(chunks),
            tail: None,
            len,
        }
    }

    /// The first `count` entries, shared with these: the chunks before the cut
    /// are the same chunks, and the entries of a chunk cut in two become
    /// links, as pushes would have made them.
    ///
    /// # Cost
    ///
    /// A copy of the list of `count / 8` chunks and at most seven links when
    /// the cut falls in the chunks; at most seven steps along the links when
    /// it falls after them.
    fn first(&self, len: usize) -> Self {
        if len >= self.len {
            return self.clone();
        }
        if len >= self.chunked() {
            let mut tail = self.tail.clone();
            for _ in len..self.len {
                tail = tail.and_then(|link| link.before.clone());
            }
            return Entries {
                chunks: Rc::clone(&self.chunks),
                tail,
                len,
            };
        }
        let full = len / CHUNK;
        let mut first = Entries {
            chunks: Rc::new(self.chunks.get(..full).unwrap_or_default().to_vec()),
            tail: None,
            len: full.saturating_mul(CHUNK),
        };
        let cut = self
            .chunks
            .get(full)
            .map(|chunk| chunk.as_slice())
            .unwrap_or_default();
        for entry in cut.iter().take(len % CHUNK) {
            first = first.pushed(entry.clone());
        }
        first
    }

    /// The entries after the chunks, the first first. There are fewer than
    /// [`CHUNK`], so they are gathered in place.
    fn tail_entries(&self) -> impl Iterator<Item = &Entry> {
        let mut links: [Option<&Entry>; CHUNK] = [None; CHUNK];
        let mut link = self.tail.as_deref();
        for slot in &mut links {
            let Some(at) = link else {
                break;
            };
            *slot = Some(&at.entry);
            link = at.before.as_deref();
        }
        links.into_iter().rev().flatten()
    }

    fn iter(&self) -> impl Iterator<Item = &Entry> {
        self.chunks
            .iter()
            .flat_map(|chunk| chunk.iter())
            .chain(self.tail_entries())
    }

    /// True when the two are one list, not two equal ones.
    fn same(&self, other: &Entries) -> bool {
        let tails = match (&self.tail, &other.tail) {
            (None, None) => true,
            (Some(one), Some(two)) => Rc::ptr_eq(one, two),
            _ => false,
        };
        self.len == other.len && tails && Rc::ptr_eq(&self.chunks, &other.chunks)
    }
}

/// The locals in scope, the first bound first, and the kind of position the
/// walk stands in. A local's de Bruijn level is its place in the list.
///
/// # Invariants
///
/// `env` holds one value for each local, the last bound first: the definition of
/// a local that has one, else the variable of its level. So `env` and the entries
/// have the same length, and the level of a local is its place in them. Two
/// contexts made from one another share their list of entries, and a change of
/// position, of `opens` or of `asked` copies none of them. `push` clears `opens`
/// and `asked`, which belong to the one function about to be typed.
///
/// # Mirrors
///
/// `lus_core::check::typing::Locals`, the locals a term stands under.
#[derive(Clone, Debug, Default)]
pub struct Context {
    entries: Entries,
    /// The value of each local, the last bound first: its definition, or the
    /// variable of its level. Terms under this context evaluate in it.
    env: Env,
    position: Position,
    /// True inside the body of a tracked function, which emits no code and
    /// ends (`lang.md` 2.5, 2.8).
    tracked_function: bool,
    /// The kind of the function type that the function about to be typed is
    /// checked against, when it is written where one is expected.
    opens: Option<Kind>,
    /// The function type that the function about to be typed is checked
    /// against, when it is written where one is expected.
    asked: Option<Value>,
    /// True for the record a definition of the top level is, and for a
    /// record written in a field of a record that is held: the names in its
    /// fields are held there and run nothing, and the definition's name
    /// stands for it (`lang.md` 2.8). Typing clears it for any other term.
    held: bool,
    /// The records the body of the global being typed gives back: each is
    /// held as the value of a definition is (`lang.md` 2.8).
    results: Option<std::rc::Rc<crate::fx::FxSet<TermId>>>,
    /// True for the call whose field a projection reads, where the fields of
    /// what its callee gives back are known: the callee's name is read for
    /// that field alone, and is no mention (`lang.md` 2.8). Typing clears
    /// it past the head of the call.
    projected: bool,
}

impl Context {
    /// The context with no local, where every global's type is checked.
    pub fn new() -> Self {
        Context::default()
    }

    /// This context with one more local, bound last. A local that a term in
    /// an erased position binds, a parameter of a lambda there among them,
    /// is held at `ghost` (`lang.md` 1.1).
    ///
    /// # Cost
    ///
    /// One link on the shared list of entries and one on `env`: constant time. The
    /// push that fills a chunk of eight entries copies those eight and the list of
    /// chunks, `depth / 8` links; no other entry is copied.
    ///
    /// # Called by
    ///
    /// [`crate::typing::Context::push_as`], `crate::formation::Walk::fields`,
    /// `crate::forms::record_of`, `crate::matching::refine`,
    /// [`crate::typing::checked_type`].
    pub fn push(&self, local: Local) -> Self {
        let value = match &local.definition {
            Some(value) => value.clone(),
            None => Value::var(self.depth()),
        };
        let entries = self.entries.pushed(Entry {
            local,
            closedness: Closedness::ByType,
            refined: false,
            zero: self.position == Position::Erased,
            tracked: false,
            names_loop: false,
        });
        Context {
            entries,
            env: self.env.push(value),
            position: self.position,
            tracked_function: self.tracked_function,
            opens: None,
            asked: None,
            held: false,
            results: self.results.clone(),
            projected: false,
        }
    }

    /// True when the two contexts hold one list of locals: the same entries,
    /// not equal ones. One made from the other by a change of position does.
    ///
    /// # Cost
    ///
    /// Constant time: compares the pointers of the lists, not their entries.
    ///
    /// # Called by
    ///
    /// [`crate::class::class_of`].
    pub(crate) fn same_locals(&self, other: &Context) -> bool {
        self.entries.same(&other.entries)
    }

    /// The locals in scope, the first bound first.
    pub fn locals(&self) -> impl Iterator<Item = &Local> {
        self.entries.iter().map(|entry| &entry.local)
    }

    /// This context with one more local, bound last, that stands to the rule
    /// of closed terms as `closedness` says.
    ///
    /// # Cost
    ///
    /// One [`Context::push`] and one edit of the last entry, which copies that
    /// link (or, when the push filled a chunk, that chunk and the list of
    /// chunks): constant time but for the push that fills a chunk, as
    /// [`Context::push`] says.
    ///
    /// # Called by
    ///
    /// [`crate::typing::open_binder`], [`crate::typing::let_body`],
    /// [`crate::typing::fix_type`], [`crate::matching::open_branch`],
    /// `crate::matching::bind_fields`.
    pub fn push_as(&self, local: Local, closedness: Closedness) -> Self {
        let mut cx = self.push(local);
        if let Some(last) = cx.entries.last_mut() {
            last.closedness = closedness;
        }
        cx
    }

    /// The same context, with its last local held at `ghost` (`lang.md` 1.2):
    /// it names no value the program has in hand.
    ///
    /// # Cost
    ///
    /// One edit of the last entry: constant time when it is among the last seven;
    /// when it just filled a chunk, the edit copies that chunk and the list of
    /// `depth / 8` chunks, since the entries are shared with the context this one
    /// was made from.
    ///
    /// # Called by
    ///
    /// [`crate::typing::let_body`], `crate::matching::bind_fields`,
    /// `crate::arith::open_goal`.
    pub(crate) fn last_held_at_zero(mut self) -> Self {
        if let Some(last) = self.entries.last_mut() {
            last.zero = true;
        }
        self
    }

    /// The same context, with its last local held in the program, though it
    /// was pushed in an erased position: a binder of a function type that
    /// runs, held as declared (`lang.md` 1.2). A call given it is read in
    /// the type as in the body (rule 6 of 1.3).
    ///
    /// # Cost
    ///
    /// One edit of the last entry, as [`Context::last_held_at_zero`].
    ///
    /// # Called by
    ///
    /// `crate::typing::open_binder`.
    fn last_held_in_program(mut self) -> Self {
        if let Some(last) = self.entries.last_mut() {
            last.zero = false;
        }
        self
    }

    /// The same context, with its last local held `tracked` (`lang.md` 1.2,
    /// 2.4): it is out of the program.
    ///
    /// # Cost
    ///
    /// One edit of the last entry, as [`Context::last_held_at_zero`].
    ///
    /// # Called by
    ///
    /// [`crate::typing::open_binder`], [`crate::typing::let_body`],
    /// `crate::matching::bind_fields`.
    pub(crate) fn last_held_tracked(mut self) -> Self {
        if let Some(last) = self.entries.last_mut() {
            last.tracked = true;
        }
        self
    }

    /// The same context, with its last local the name of a loop that is no
    /// action, in the body of that loop: a call of it is a term (`lang.md`
    /// 2.14, rule 6 of 1.3).
    ///
    /// # Cost
    ///
    /// One edit of the last entry, as [`Context::last_held_at_zero`].
    ///
    /// # Called by
    ///
    /// [`crate::typing::fix_type`].
    pub(crate) fn last_names_loop(mut self) -> Self {
        if let Some(last) = self.entries.last_mut() {
            last.names_loop = true;
        }
        self
    }

    /// Whether the local at `lvl` is the name of a loop that is no action.
    pub(crate) fn names_loop_at(&self, lvl: Lvl) -> bool {
        self.entries
            .get(lvl.0 as usize)
            .is_some_and(|entry| entry.names_loop)
    }

    /// Whether the local at `lvl` is held `tracked`.
    pub(crate) fn tracked_at(&self, lvl: Lvl) -> bool {
        self.entries
            .get(lvl.0 as usize)
            .is_some_and(|entry| entry.tracked)
    }

    /// Whether the local at `lvl` is held at `ghost` though its type may be in
    /// the program: a binding written `ghost`, or a name a pattern binds from a
    /// field that is erased or in an erased position.
    pub(crate) fn zero_at(&self, lvl: Lvl) -> bool {
        self.entries
            .get(lvl.0 as usize)
            .is_some_and(|entry| entry.zero)
    }

    /// Whether the local at `lvl` is held in the program: no binder written
    /// `ghost`, no key's closed stand-in, no erased function's parameter, and a
    /// type that is in the program (`lang.md` 1.2, 2.10). Its value is then
    /// one the program has in hand.
    ///
    /// # Cost
    ///
    /// One [`crate::class::class_of`] of the type of the local, which keeps its
    /// last answer, so the same type under the same locals again is free; and,
    /// when the local has a definition, one [`crate::cells::in_hand`] of it.
    ///
    /// # Called by
    ///
    /// `crate::cells::held_by_name_at`.
    pub(crate) fn held_in_program<S: Terms>(
        &self,
        kernel: &mut Kernel<'_, S>,
        lvl: Lvl,
    ) -> Result<bool, Refusal> {
        let Some(local) = self.at_level(lvl) else {
            return Ok(false);
        };
        let (ty, definition) = (local.ty.clone(), local.definition.clone());
        let held = self
            .entries
            .get(lvl.0 as usize)
            .is_some_and(|entry| !entry.zero && !entry.tracked)
            && !matches!(self.closedness(lvl), Closedness::Closed)
            && matches!(
                class::class_of(kernel, self, &ty)?,
                class::Class4::Many | class::Class4::One
            );
        if held {
            return Ok(true);
        }
        // A local that stands for a value is in hand where that value is.
        match definition {
            Some(definition) => crate::cells::in_hand_typed(kernel, self, &definition, &ty),
            None => Ok(false),
        }
    }

    /// How the local at `lvl` stands to the rule of closed terms. A level out
    /// of scope is read by its type, which then refuses it.
    pub fn closedness(&self, lvl: Lvl) -> Closedness {
        self.entries
            .get(lvl.0 as usize)
            .map_or(Closedness::ByType, |entry| entry.closedness)
    }

    /// This context, with each of its locals standing to the rule of closed
    /// terms as the one at the same level of `other` does, and naming a
    /// loop where that one does: what a context read again under new
    /// definitions keeps.
    ///
    /// # Cost
    ///
    /// Reads two entries for each local of the shorter context, so linear in
    /// the depth on every call, and copies an entry only where the two differ;
    /// the first copy also copies the list of `depth / 8` chunks.
    /// `crate::matching::refine` calls it once for each branch of a `match`
    /// that changes a local, so a `match` of `b` branches under `d` locals
    /// costs `b` times `d` here.
    ///
    /// # Called by
    ///
    /// `crate::matching::refine`.
    pub fn closedness_of(&self, other: &Context) -> Self {
        let mut cx = self.clone();
        for at in 0..cx.entries.len.min(other.entries.len) {
            let (Some(found), Some(entry)) = (other.entries.get(at), cx.entries.get(at)) else {
                continue;
            };
            let kept = (found.closedness, found.zero, found.names_loop);
            if kept != (entry.closedness, entry.zero, entry.names_loop)
                && let Some(entry) = cx.entries.get_mut(at)
            {
                (entry.closedness, entry.zero, entry.names_loop) = kept;
            }
        }
        cx
    }

    /// True when a branch of an enclosing `match` gave the local at `lvl` its
    /// definition. From there on the local stands for that value in the whole
    /// context, and is no variable a later branch defines again (`lang.md`
    /// 2.6).
    pub fn refined(&self, lvl: Lvl) -> bool {
        self.entries
            .get(lvl.0 as usize)
            .is_some_and(|entry| entry.refined)
    }

    /// This context, with the locals at `levels` marked as defined by a
    /// branch, as [`Context::refined`] reads them.
    ///
    /// # Cost
    ///
    /// Clones the context (shared) and edits one entry for each level it is
    /// given: the first edit copies the list of `depth / 8` chunks, and each
    /// edit copies one chunk of eight entries or at most seven links. Linear in
    /// the number of levels given, with `depth / 8` once.
    ///
    /// # Called by
    ///
    /// `crate::matching::refine`, [`crate::matching::open_branch`],
    /// `crate::matching::bind_fields`.
    pub(crate) fn with_refined(&self, levels: impl IntoIterator<Item = Lvl>) -> Self {
        let mut cx = self.clone();
        for lvl in levels {
            if !cx.refined(lvl)
                && let Some(entry) = cx.entries.get_mut(lvl.0 as usize)
            {
                entry.refined = true;
            }
        }
        cx
    }

    /// How many locals are in scope: the level the next one gets.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.entries.len).unwrap_or(u32::MAX))
    }

    /// The local at the level `lvl`, or `None` when it is not in scope.
    pub fn at_level(&self, lvl: Lvl) -> Option<&Local> {
        self.entries.get(lvl.0 as usize).map(|entry| &entry.local)
    }

    /// The local that the index `ix` means, or `None` when it reaches past
    /// the context.
    pub fn at_index(&self, ix: Ix) -> Option<&Local> {
        self.at_level(Lvl::of_index(self.depth(), ix)?)
    }

    /// The value of every local, which is the environment a term of this
    /// context evaluates in.
    pub fn env(&self) -> &Env {
        &self.env
    }

    /// The kind of position the walk stands in.
    pub fn position(&self) -> Position {
        self.position
    }

    /// The same locals, in a position of that kind.
    ///
    /// # Cost
    ///
    /// Constant time: shares the entries and the environment.
    pub fn with_position(&self, position: Position) -> Self {
        Context {
            position,
            ..self.clone()
        }
    }

    /// The same locals, in an erased position.
    pub fn erased(&self) -> Self {
        self.with_position(Position::Erased)
    }

    /// The position of what is given to a binder held at `class` (`lang.md`
    /// 1.1, 2.4): erased when the binder is, tracked when the binder is held
    /// `tracked`, and as this one is otherwise. In a tracked position nothing
    /// is in the program, so what a binder of class `free` is given there is
    /// only mentioned.
    ///
    /// # Cost
    ///
    /// Constant time: shares the entries and the environment.
    ///
    /// # Called by
    ///
    /// [`crate::typing::app_type`], [`crate::typing::let_body`],
    /// [`crate::typing::tuple_type`].
    pub fn under(&self, class: Class) -> Self {
        match (self.position, class) {
            (_, Class::Zero) | (Position::Tracked, Class::Many) => self.erased(),
            (Position::Runtime, Class::Tracked) => self.with_position(Position::Tracked),
            _ => self.clone(),
        }
    }

    /// The class a value built in this position is held at (`lang.md` 2.4):
    /// its fields are held as the fields of a value of that class are.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// [`crate::typing::app_type`], [`crate::typing::tuple_type`],
    /// `crate::matching::bind_fields`.
    pub fn holding(&self) -> Class {
        match self.position {
            Position::Runtime => Class::One,
            Position::Tracked => Class::Tracked,
            Position::Erased => Class::Zero,
        }
    }

    /// True inside the body of a tracked function.
    pub fn in_tracked_function(&self) -> bool {
        self.tracked_function
    }

    /// The same locals, as the body of a tracked function stands: in a
    /// tracked position, where no code is (`lang.md` 2.5).
    ///
    /// # Cost
    ///
    /// Constant time: shares the entries and the environment.
    ///
    /// # Called by
    ///
    /// [`crate::typing::lam_type`], [`crate::typing::fix_type`],
    /// [`crate::typing::check_global_parts`].
    pub fn tracked_function(&self) -> Self {
        Context {
            position: Position::Tracked,
            tracked_function: true,
            ..self.clone()
        }
    }

    /// The same locals, each local of `types` with that type instead: the
    /// context an instance that gives those binders other types reads.
    ///
    /// # Cost
    ///
    /// A copy of the list of entries, linear in the depth.
    ///
    /// # Called by
    ///
    /// `crate::instances::given_ghosts`.
    pub(crate) fn retyped(&self, types: &BTreeMap<Lvl, Value>) -> Self {
        let mut entries = Entries::default();
        for (level, entry) in self.entries.iter().enumerate() {
            let mut entry = entry.clone();
            if let Some(ty) = u32::try_from(level)
                .ok()
                .and_then(|level| types.get(&Lvl(level)))
            {
                entry.local.ty = ty.clone();
            }
            entries = entries.pushed(entry);
        }
        Context {
            entries,
            ..self.clone()
        }
    }

    /// The first `count` locals of this context, shared with it, at its
    /// position and inside the body of a tracked function when this one is,
    /// with no function about to be typed: what pushing those locals again
    /// on a context with none gives, with what each entry says of its local
    /// kept.
    ///
    /// # Cost
    ///
    /// [`Entries::first`] and one [`Env::first`]: `count / 8` links at most,
    /// and a logarithm of the depth.
    ///
    /// # Called by
    ///
    /// `crate::matching::refine`.
    pub fn first_locals(&self, len: Lvl) -> Self {
        Context {
            entries: self.entries.first(len.0 as usize),
            env: self.env.first(len.0),
            position: self.position,
            tracked_function: self.tracked_function,
            opens: None,
            asked: None,
            held: false,
            results: self.results.clone(),
            projected: false,
        }
    }

    /// The same locals, for a record that is held: the value of a definition
    /// of the top level, or a record written in a field of one that is.
    ///
    /// # Cost
    ///
    /// Constant time: shares the entries and the environment.
    ///
    /// # Called by
    ///
    /// [`crate::typing::check_global_parts`], [`crate::typing::app_type`],
    /// [`crate::typing::tuple_type`].
    pub(crate) fn holding_record(&self) -> Self {
        Context {
            held: true,
            ..self.clone()
        }
    }

    /// The same locals, for a term that is no held record.
    ///
    /// # Cost
    ///
    /// Constant time: shares the entries and the environment.
    fn unheld(&self) -> Self {
        Context {
            held: false,
            projected: false,
            ..self.clone()
        }
    }

    /// The same locals, for the body of a global that gives back the records
    /// `results`: each is held where it stands (`lang.md` 2.8).
    fn giving_back(&self, results: crate::fx::FxSet<TermId>) -> Self {
        Context {
            results: Some(std::rc::Rc::new(results)),
            ..self.clone()
        }
    }

    /// The same locals, for a call whose field a projection reads off what
    /// its callee gives back: the callee's name is no mention there.
    fn projecting(&self) -> Self {
        Context {
            projected: true,
            ..self.clone()
        }
    }

    /// True for a record the global being typed gives back.
    fn gives_back(&self, term: TermId) -> bool {
        self.results
            .as_ref()
            .is_some_and(|results| results.contains(&term))
    }

    /// This context with the local at `lvl` no longer held `tracked`.
    ///
    /// # Cost
    ///
    /// Nothing where it is not; otherwise one edit, as
    /// [`Context::with_refined`] makes one.
    ///
    /// # Called by
    ///
    /// `crate::matching::refine`.
    pub(crate) fn untracked(mut self, lvl: Lvl) -> Self {
        if self.tracked_at(lvl)
            && let Some(entry) = self.entries.get_mut(lvl.0 as usize)
        {
            entry.tracked = false;
        }
        self
    }

    /// The same locals, with the kind of function type that the function
    /// about to be typed is checked against, and with no such type.
    fn opening(&self, kind: Option<Kind>) -> Self {
        Context {
            opens: kind,
            asked: None,
            ..self.clone()
        }
    }

    /// The same locals, with the function type that the function about to
    /// be typed is checked against, of that kind.
    fn opening_at(&self, kind: Option<Kind>, asked: &Value) -> Self {
        Context {
            opens: kind,
            asked: Some(asked.clone()),
            ..self.clone()
        }
    }

    /// The same locals, with the local at `lvl` standing to the rule of
    /// closed terms as `closedness` says.
    ///
    /// # Cost
    ///
    /// Clones the context (shared) and edits one entry: copies the list of
    /// `depth / 8` chunks and one chunk of eight entries, or at most seven links.
    ///
    /// # Called by
    ///
    /// [`crate::typing::held_by_kind`], `crate::marks::Walk::open_state`.
    pub(crate) fn with_closedness(&self, lvl: Lvl, closedness: Closedness) -> Self {
        let mut cx = self.clone();
        if let Some(entry) = cx.entries.get_mut(lvl.0 as usize) {
            entry.closedness = closedness;
        }
        cx
    }
}

/// The place of a term, for a refusal or a level constraint.
fn place<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> Origin {
    kernel.store.origin(term).unwrap_or(Origin::CHECKER)
}

/// The type of the name a `Fix` written in `cx` calls itself by: the
/// function type of its binders to its result.
///
/// # Cost
///
/// Constant time: one lookup of the `Fix` and one clone of the environment.
///
/// # Called by
///
/// `crate::atomic::Walk::function`, `crate::atomic::Walk::looped`,
/// `crate::marks::Walk::count_function`, `crate::marks::Walk::count_loop`,
/// [`crate::typing::checked_type`].
pub fn self_type<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    id: FixId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    Ok(self_name_type(
        cx.env(),
        data.telescope,
        data.result,
        PiClass::Computed,
    ))
}

/// The type of the name a `Fix` calls itself by, under `env`, the scope it
/// stands in: its binders and its result, of the kind `class` says.
///
/// # Cost
///
/// Constant time: clones the environment twice.
///
/// # Called by
///
/// [`crate::action::loop_acts_by_type`],
/// `crate::class::Walk::local_function`,
/// [`crate::typing::class_fits_step`], [`crate::typing::fix_type`],
/// [`crate::typing::self_type`].
pub(crate) fn self_name_type(
    env: &Env,
    telescope: TelescopeId,
    result: TermId,
    class: PiClass,
) -> Value {
    Value::new(ValueKind::Pi(
        Telescope::of_term(env.clone(), telescope),
        Closure::Term {
            env: env.clone(),
            term: result,
        },
        class,
    ))
}

/// The type of a term in `cx` that typing checked already, for a walk over
/// a checked body. The common heads are read directly, so that nothing is
/// checked twice; the rest asks `type_of`.
///
/// # Cost
///
/// Reads the type off the term without checking it again: a variable or a global
/// is one lookup; a call is one `checked_type` of its head, one
/// [`crate::eval::whnf`], one [`crate::eval::eval`] for each argument and one
/// [`crate::eval::open`]; a binding evaluates its type and value and goes on to
/// its body; a `match` evaluates its scrutinee and its motive. Any other head asks
/// [`type_of`], which checks the term again. A walk that calls it at every node of
/// a body evaluates the arguments of a call once for each call that encloses it,
/// so a chain of `n` nested calls costs the square of `n`.
///
/// # Called by
///
/// `crate::marks::Walk::count_function`, `crate::marks::Walk::count_match`,
/// `crate::marks::Walk::head_function`, `crate::atomic::Walk::matched`,
/// `lus_backend::lower::judge`.
pub fn checked_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let at = place(kernel, term);
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let env = cx.env().clone();
    match node {
        Term::Var(ix) => match cx.at_index(ix) {
            Some(local) => Ok(local.ty.clone()),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id, written) => eval::mention_type(kernel, id, written, at),
        Term::App(fun, args) => {
            let fun_ty = match store.term(fun) {
                // A bare constructor or type former is typed without a
                // check of anything.
                Some(Term::Ctor(..) | Term::TypeCon(..)) => type_of(kernel, cx, fun)?,
                _ => checked_type(kernel, cx, fun)?,
            };
            // A proof of an equality of functions is called as the
            // function its type stands for (`lang.md` 1.5).
            let fun_ty = crate::equality::opened(kernel, cx, &fun_ty)?;
            let ValueKind::Pi(_, closure, _) = fun_ty.kind() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let mut values = Vec::with_capacity(args.len() as usize);
            for &arg in store.terms(args) {
                values.push(eval(kernel, &env, arg)?);
            }
            let made = open(kernel, closure, &values, at)?;
            if let Some(Term::Ctor(ctor, ..)) = store.term(fun) {
                made_where_seen(kernel, cx, ctor, &made, at)?;
            }
            Ok(made)
        }
        // Typing checked that the value form has the type of the term, and
        // reading it runs nothing again.
        Term::Const(_, form) => checked_type(kernel, cx, form),
        Term::Fix(id) => {
            let Some(data) = store.fix_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if data.kind == FixKind::Loop && store.telescope_len(data.telescope) == 0 {
                return eval(kernel, &env, data.result);
            }
            self_type(kernel, cx, id, at)
        }
        Term::Let(id) => {
            let Some(data) = store.let_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let ty = eval(kernel, &env, data.ty)?;
            let value = match action::bound_new_value(kernel, &env, data.value, at)? {
                Some(value) => value,
                None => eval(kernel, &env, data.value)?,
            };
            let inner = cx.push(Local {
                ty,
                definition: Some(value),
            });
            checked_type(kernel, &inner, data.body)
        }
        Term::Match(id) => {
            let Some(data) = store.match_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let scrutinee = eval(kernel, &env, data.scrutinee)?;
            eval(kernel, &env.push(scrutinee), data.motive)
        }
        // A field of a record or a tuple typed already: the type of the
        // base, read the same way, gives the field's.
        Term::Proj(base, field, _) => {
            let base_ty = checked_type(kernel, cx, base)?;
            let base_ty = whnf(kernel, &base_ty)?;
            let base_ty = crate::equality::opened(kernel, cx, &base_ty)?;
            proj_field_type(kernel, cx, base, &base_ty, field, at)
        }
        // A tuple writes its type.
        Term::Tuple(ty, _) => eval(kernel, &env, ty),
        // A function typed already: its binders as written, and the type of
        // its body under them, read the same way.
        Term::Lam(telescope, body) => {
            let telescope = Telescope::of_term(env.clone(), telescope);
            let list = binders(kernel, &telescope, at)?;
            let first = cx.depth();
            let mut inner = cx.clone();
            let mut vars = Vec::with_capacity(list.len());
            for binder in &list {
                let ty = binder_type(kernel, &telescope, binder, &vars)?;
                vars.push(Value::var(inner.depth()));
                inner = inner.push(Local {
                    ty,
                    definition: None,
                });
            }
            let result = checked_type(kernel, &inner, body)?;
            let count = u32::try_from(list.len()).map_err(|_| kernel.refuse(at, Why::Limit))?;
            let body = Closure::Value {
                first,
                count,
                value: result,
            };
            Ok(Value::new(ValueKind::Pi(
                telescope,
                body,
                PiClass::Computed,
            )))
        }
        _ => type_of(kernel, cx, term),
    }
}

/// The type of `term` in `cx`, after its subterms are checked.
///
/// # Cost
///
/// Visits each subterm once, one level deeper each time, so linear in the size
/// of the term, plus what each node adds. A call checks each argument with
/// [`check`] and evaluates it again with [`crate::eval::eval`] for its value,
/// so an argument is walked once more by every call that encloses it: a chain
/// of `n` nested calls costs the square of `n`. Where a local is in scope, a
/// lambda and a local function walk their whole body for what they capture, and
/// read the facts of the locals they name (kept for the global, so each local
/// once); a lambda nested in `n` others is walked `n` times. A `Pi` evaluates
/// its own type once to read its kind. A binding checks its value, evaluates
/// its type and value, and asks [`binding_scale`]; a binding of the cell of a
/// local walks the rest of its block with [`crate::forms::frame_mark_ends`]. A
/// form is typed by [`crate::forms::type_of_form`], which reads its whole
/// record. The levels it meets are written to the level graph, one constraint
/// each.
///
/// # Mirrors
///
/// `lus_core::check::typing::type_of`, the type of a term under the binders it
/// stands in (`lang.md` 1.3). The core reads the type a term declares and does not
/// check its arguments; this checks every part.
///
/// # Called by
///
/// [`crate::typing::check_asked`], [`crate::typing::app_type`],
/// [`crate::typing::is_type`], [`crate::forms::type_of_form`],
/// [`crate::action::is_term`].
pub fn type_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<Value, Refusal> {
    let at = place(kernel, term);
    enter(kernel, at)?;
    let near = kernel.cache.near;
    if !at.is_checker() {
        kernel.cache.near = at;
    }
    let found = type_of_term(kernel, cx, term, at);
    kernel.cache.near = near;
    leave(kernel);
    found
}

fn type_of_term<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // Only a record is held: what any other term holds is typed as it
    // stands. A record the global gives back is held as the value of a
    // definition is (`lang.md` 2.8). Only the head of a projected call is
    // projected.
    let record = ending::is_record(store, term);
    let changed;
    let cx = if record && cx.gives_back(term) && !cx.held {
        changed = cx.holding_record();
        &changed
    } else if (cx.held && !record)
        || (cx.projected && !matches!(node, Term::App(..) | Term::Global(..)))
    {
        changed = cx.unheld();
        &changed
    } else {
        cx
    };
    match node {
        Term::Form(_) => forms::type_of_form(kernel, cx, term, at),
        Term::Array(elem, len) => cells::array_type(kernel, cx, elem, len, at),
        Term::List(elem, items) => {
            let items = store.terms(items).to_vec();
            cells::list_type(kernel, cx, elem, &items, at)
        }
        Term::Repeat(elem, item, count) => cells::repeat_type(kernel, cx, elem, item, count, at),
        Term::Const(written, form) => const_type(kernel, cx, written, form, at),
        Term::Cast(range) => cast_type(kernel, cx, range, at),
        Term::Ap(range) => ap_type(kernel, cx, range, at),
        Term::Var(ix) => match cx.at_index(ix) {
            Some(local) => Ok(local.ty.clone()),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id, written) => {
            match cx.projected {
                // What the callee gives back is read field by field by the
                // projection; the callee itself still has to end.
                true => ending::callee_in(kernel, cx, id, at)?,
                false => ending::mention_in(kernel, cx, id, at)?,
            }
            global_type(kernel, id, written, at)
        }
        Term::TypeCon(id, written) => {
            let instance = eval::former_instance_at(kernel, &Env::new(), id, written, at)?;
            type_con_type(kernel, id, &instance, at)
        }
        Term::Ctor(id, written) => {
            let Some(former) = kernel.signature.ctor(id).map(|decl| decl.type_con) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let instance = eval::former_instance_at(kernel, &Env::new(), former, written, at)?;
            let ty = ctor_type(kernel, id, &instance, at)?;
            // A constructor of no parameter and no field is a value as it
            // stands.
            if !matches!(ty.kind(), ValueKind::Pi(..)) {
                made_where_seen(kernel, cx, id, &ty, at)?;
            }
            Ok(ty)
        }
        Term::Meta(_) | Term::MetaIn(..) => Err(kernel.refuse(at, Why::Meta)),
        Term::Sort(level, _) => {
            // `Type` at `l` is a value of `Type` at a level above it
            // (`lang.md` 1.4); a class on it selects types and changes no
            // level.
            let lower = kernel.levels.of_core(level);
            let upper = kernel.levels.fresh();
            kernel.levels.less(lower, upper, kernel.global, at);
            Ok(Value::new(ValueKind::Sort(upper, SortClass::Any)))
        }
        Term::Pi(telescope, body, class) => {
            // The type of a binder may speak of the binders before it, and
            // an erased function holds each of them at `ghost`: a call through
            // one is a term there (`lang.md` 1.2, rule 6 of 1.3). So the
            // kind is read before the binders are typed. A type that cannot
            // be read is refused where its parts are typed, so here it only
            // counts as one that runs.
            let read = eval(kernel, cx.env(), term)
                .and_then(|ty| class::kind_of_function(kernel, cx, &ty))
                .unwrap_or(None);
            let kind = read.unwrap_or(Kind::Runs);
            if read == Some(Kind::Runs)
                && class == PiClass::Computed
                && !kernel.signature.runs_in_checker(kernel.global)
            {
                formation::key_types_name_keys(kernel, cx, telescope)?;
            }
            // A binder the type calls through is a function value whose
            // calls are terms (rule 6 of `lang.md` 1.3).
            let called = crate::action::called_through(kernel, telescope, body);
            let (inner, mut levels) = open_telescope_called(
                kernel,
                cx,
                (telescope, &called),
                kind,
                Binds::FunctionType,
                at,
            )?;
            let inner = held_by_kind(kernel, cx, &inner, read)?;
            levels.push((is_type(kernel, &inner.erased(), body)?, place(kernel, body)));
            if !gives_const(kernel, telescope) {
                let result = eval(kernel, inner.env(), body)?;
                gives_no_choice(kernel, &inner, &result, kind, place(kernel, body))?;
            }
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Lam(telescope, body) => lam_type(kernel, cx, telescope, body, at),
        Term::App(fun, args) => {
            let made = app_type(kernel, cx, fun, args, at)?;
            if let Some(Term::Ctor(ctor, ..)) = kernel.store.term(fun) {
                made_where_seen(kernel, cx, ctor, &made, at)?;
            }
            Ok(made)
        }
        Term::Let(id) => let_type(kernel, cx, id, at),
        Term::TupleTy(telescope, written) => {
            // The only class a mark may state on a tuple type is `ghost`
            // (`lang.md` 2.13).
            if written.is_some_and(|class| class != Class::Zero) {
                return Err(kernel.refuse(at, Why::Class));
            }
            // The self name binds nothing in the core: a field that names an
            // earlier one through it is that field's variable (`lang.md`
            // 2.13), so the telescope is an ordinary one.
            let (_, levels) = open_telescope(kernel, cx, telescope, Kind::Runs, Binds::Fields, at)?;
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Tuple(ty, fields) => tuple_type(kernel, cx, ty, fields, at),
        Term::Proj(base, field, _) => proj_type(kernel, cx, base, field, at),
        Term::Match(id) => match_type(kernel, cx, id, at),
        Term::Fix(id) => fix_type(kernel, cx, id, at),
        Term::Nat(_) => match kernel.signature.builtins().type_con(Known::PreludeNatural) {
            Some(nat) => Ok(Value::new(ValueKind::type_con(nat, Few::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Integer(ty, bits) => integer_type(kernel, ty, bits, at),
        // A string literal is the address of its bytes, a `Pointer(Text)`
        // (`lang.md` 2.11).
        Term::Str(_) => {
            let builtins = kernel.signature.builtins();
            let Some(text) = builtins.global(Known::EffectsText) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let text = Value::new(ValueKind::Global(text, Few::new(), None));
            let Some(reference) = builtins.global(Known::MemoryPointer) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            Ok(Value::new(ValueKind::Global(
                reference,
                few![Elim::App(few![text])],
                None,
            )))
        }
        Term::Decided(id) => decided_type(kernel, id, at),
    }
}

/// Checks that `term` has the type `expected` in `cx`: its type, as
/// `type_of` finds it, converts with `expected` (`Why::Mismatch` else). A
/// type at one level is also a type at every level above it (`lang.md` 1.4),
/// so a `Sort` found where a `Sort` is expected only asks for `<=`. Where
/// `c Type` is expected, the type given must also be of class `c`, which its
/// class decides and conversion never does (`Why::Class` else). A list
/// literal or a repeat checked against an `Array` is a value of it by its
/// length, and in an erased position so is a list of contents of that length
/// (`lang.md` 2.10).
///
/// # Cost
///
/// One [`type_of`] of `term`, which is where the walk of the term costs, then one
/// [`crate::eval::whnf`] of each of the two types and one [`crate::conv::conv`] of
/// them. Where the expected type is an array, a list, a repeat or a function
/// written in place, it first looks at the term to see how it stands there: a
/// function written in place has its class read down its whole chain of binders
/// and bodies, and the sorts it asks of a `match` are noted by a walk down the
/// same chain, once for each function nested in it. Nothing is kept between calls.
///
/// # Mirrors
///
/// `lus_core::check::typing::typed_against`, that a term is a value of the type
/// its place states (`lang.md` 2.10).
///
/// # Called by
///
/// [`crate::typing::check_in`], [`crate::typing::app_type`],
/// `crate::matching::ctor_branch`, `crate::forms::closed_value_type`,
/// `crate::arith::prove_goal`.
pub fn check<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    check_in(kernel, cx, term, expected, false)
}

/// [`check`], where `binding` says that `term` is the value of a binding:
/// the one place the cell of a local stands (`lang.md` 2.10).
fn check_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
    binding: bool,
) -> Result<(), Refusal> {
    // A block gives what its last expression gives, so that expression
    // stands where the array is expected, with the bindings in scope: a list
    // there is a value of the array by its length (`lang.md` 2.7, 2.10).
    if let Some(Term::Let(id)) = kernel.store.term(term)
        && matches!(whnf(kernel, expected)?.kind(), ValueKind::Array(..))
    {
        let at = place(kernel, term);
        enter(kernel, at)?;
        let checked = match let_body(kernel, cx, id, at) {
            Ok((inner, body)) => check(kernel, &inner, body, expected),
            Err(refusal) => Err(refusal),
        };
        leave(kernel);
        return checked;
    }
    // In an erased position an array is the list of the contents of its
    // cells (`lang.md` 2.10).
    // Each of the two types the term only against the one type it reads,
    // so at most one of them gives a type, which is not found again below.
    let mut typed = None;
    for stands in [cells::array_content, cells::content_list] {
        match stands(kernel, cx, term, expected)? {
            cells::Stands::Checked => return Ok(()),
            cells::Stands::Typed(found) => typed = Some(found),
            cells::Stands::No => {}
        }
    }
    if cells::array_value(kernel, cx, term, expected)? {
        return Ok(());
    }
    // A `constant` where an array is expected: its term is checked against the
    // array, so a list literal there fits by its length, as a list does
    // (`lang.md` 2.10, 2.15).
    if let Some(Term::Const(written, form)) = kernel.store.term(term)
        && matches!(whnf(kernel, expected)?.kind(), ValueKind::Array(..))
    {
        let at = place(kernel, term);
        check(
            kernel,
            &cx.with_position(Position::Runtime),
            written,
            expected,
        )?;
        const_at(kernel, cx, written, form, expected.clone(), at)?;
        return Ok(());
    }
    // A built-in form that gives a tuple of tokens, or the address of a
    // field, is read against the type its place states.
    if forms::checked(kernel, cx, term, expected, binding)? {
        return Ok(());
    }
    let asked = ask_sorts(kernel, cx.depth(), term, expected)?;
    let checked = check_asked(kernel, cx, term, expected, typed);
    for id in asked {
        kernel.sorts_asked.remove(&id);
    }
    checked
}

/// Notes each `match` that stands where `expected` asks for a sort with a
/// class, `c Type`: `term` itself, or the body of a function written in
/// place whose expected result is such a sort. Every branch of such a
/// `match` is checked against the sort (`lang.md` 1.3, rule 2), where the
/// `match` is typed. It gives the ones noted here, which stand until the
/// check of `term` is over.
fn ask_sorts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    term: TermId,
    expected: &Value,
) -> Result<Vec<MatchId>, Refusal> {
    let store = kernel.store;
    let at = place(kernel, term);
    let mut asked = Vec::new();
    let mut term = term;
    let mut depth = depth;
    let mut expected = expected.clone();
    loop {
        let normal = whnf(kernel, &expected)?;
        // A block gives what its last expression gives: a `match` after
        // bindings, as one whose scrutinee is a call bound in front of it,
        // stands where the block does (`lang.md` 2.7).
        let (last, bound) = under_bindings(kernel, term);
        if bound > 0 {
            if !matches!(normal.kind(), ValueKind::Sort(..)) {
                return Ok(asked);
            }
            term = last;
            depth = Lvl(depth.0.saturating_add(bound));
        }
        match (normal.kind(), store.term(term)) {
            (ValueKind::Sort(_, sort), Some(Term::Match(id))) if *sort != SortClass::Any => {
                if kernel.sorts_asked.insert(id, *sort).is_none() {
                    asked.push(id);
                }
                return Ok(asked);
            }
            (ValueKind::Pi(_, closure, _), Some(node)) => {
                // The body of a local function stands under its own name
                // too, after its binders.
                let (telescope, named, body) = match node {
                    Term::Lam(telescope, body) => (telescope, 0, body),
                    Term::Fix(id) => match store.fix_data(id) {
                        Some(data) if data.kind == FixKind::Function => {
                            (data.telescope, 1, data.body)
                        }
                        _ => return Ok(asked),
                    },
                    _ => return Ok(asked),
                };
                let count = store.telescope_len(telescope);
                let vars = eval::fresh(depth, count as usize);
                // A function of another number of binders is refused where
                // its type is compared.
                let Ok(result) = open(kernel, closure, &vars, at) else {
                    return Ok(asked);
                };
                expected = result;
                depth = Lvl(depth.0.saturating_add(count).saturating_add(named));
                term = body;
            }
            _ => return Ok(asked),
        }
    }
}

/// The expression that gives the value of `term`, and how many bindings
/// stand in front of it: `term` itself and none when it is no binding.
fn under_bindings<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> (TermId, u32) {
    let store = kernel.store;
    let mut last = term;
    let mut bound = 0u32;
    while let Some(Term::Let(id)) = store.term(last) {
        let Some(data) = store.let_data(id) else {
            break;
        };
        last = data.body;
        bound = bound.saturating_add(1);
    }
    (last, bound)
}

/// [`check_in`], once the sorts `expected` asks of a `match` are noted.
/// `typed` is the type of `term` in `cx`, when it was found already.
fn check_asked<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
    typed: Option<Value>,
) -> Result<(), Refusal> {
    let found = match (written_function(kernel, term), typed) {
        (true, _) => {
            // A function written where a function type is expected is of the
            // kind of that type: its binders are held as that kind holds
            // them, and the body of a tracked one counts its tokens wherever
            // the function stands (`lang.md` 1.2, 2.5).
            let kind = class::kind_of_function(kernel, cx, expected)?;
            if kind == Some(Kind::Tracked) {
                kernel
                    .tracked_functions
                    .push((kernel.global, term, cx.clone()));
            }
            type_of(kernel, &cx.opening_at(kind, expected), term)?
        }
        (false, Some(found)) => found,
        (false, None) => type_of(kernel, cx, term)?,
    };
    let found = function_class(kernel, term, found, expected)?;
    let at = place(kernel, term);
    if !fits(kernel, cx, &found, expected, at)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    class_fits(kernel, cx, term, expected)
}

/// Checks the class of a type given where a sort with a class is expected
/// (`lang.md` 1.3, rule 2; 1.4): `term`, already of type `expected`, is of
/// class `c` when `c Type` is expected. A function written in place is
/// checked so on its body, against the result the expected function type
/// asks for: a lambda whose expected result is `ghost Type` gives a type of class
/// `ghost`. Conversion compares sorts by level alone, so this is the only place
/// the class is read.
fn class_fits<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    let at = place(kernel, term);
    enter(kernel, at)?;
    let fitted = class_fits_step(kernel, cx, term, expected, at);
    leave(kernel);
    fitted
}

fn class_fits_step<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let expected = whnf(kernel, expected)?;
    match expected.kind() {
        ValueKind::Sort(_, sort) if *sort != SortClass::Any => {
            // Each branch of a `match` was checked against the sort where
            // the `match` was typed, and its branches may differ in class.
            let (last, _) = under_bindings(kernel, term);
            if let Some(Term::Match(id)) = kernel.store.term(last)
                && kernel.sorts_asked.get(&id) == Some(sort)
            {
                return Ok(());
            }
            let given = eval(kernel, cx.env(), term)?;
            let class = class::class_of(kernel, cx, &given)?;
            if !class::fits(class, *sort) {
                return Err(kernel.refuse(at, Why::Class));
            }
            // `proposition Type` holds the claims, and no other type of class `0`
            // (`lang.md` 1.3 rule 4, 1.4).
            if *sort == SortClass::Prop && !crate::claims::is_claim(kernel, cx, &given)? {
                return Err(kernel.refuse(at, Why::Class));
            }
            Ok(())
        }
        ValueKind::Pi(_, closure, _) => {
            let store = kernel.store;
            let (telescope, fix, body) = match store.term(term) {
                Some(Term::Lam(telescope, body)) => (telescope, None, body),
                Some(Term::Fix(id)) => match store.fix_data(id) {
                    Some(data) if data.kind == FixKind::Function => {
                        (data.telescope, Some(id), data.body)
                    }
                    _ => return Ok(()),
                },
                _ => return Ok(()),
            };
            let own = Telescope::of_term(cx.env().clone(), telescope);
            let (mut inner, vars) = class::open_binders(kernel, cx, &own)?;
            let result = open(kernel, closure, &vars, at)?;
            if let Some(id) = fix {
                // The body of a local function stands under its own name too.
                let Some(data) = store.fix_data(id) else {
                    return Err(kernel.refuse(at, Why::Malformed));
                };
                let itself = self_name_type(cx.env(), telescope, data.result, PiClass::Computed);
                inner = inner.push(Local {
                    ty: itself,
                    definition: None,
                });
            }
            class_fits(kernel, &inner, body, &result)
        }
        _ => Ok(()),
    }
}

/// True when `term` is a function written in place: a lambda or a local
/// function, and no loop.
fn written_function<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> bool {
    match kernel.store.term(term) {
        Some(Term::Lam(..)) => true,
        Some(Term::Fix(id)) => {
            kernel.store.fix_data(id).map(|data| data.kind) == Some(FixKind::Function)
        }
        _ => false,
    }
}

/// The context `inner`, which stands under the binders of a function type of
/// `cx` of the kind `kind`, with each binder standing to the rule of closed
/// terms as that kind holds it (`lang.md` 1.2): every binder of an erased
/// function is held at `ghost`, and so is a binder of a tracked function
/// declared `free`. A binder held at `ghost` is closed, so a call through it is a
/// term (rule 6 of 1.3). A type whose kind could not be read is `None`: it
/// is refused where its result is typed, so here it holds as one that runs.
fn held_by_kind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    inner: &Context,
    kind: Option<Kind>,
) -> Result<Context, Refusal> {
    let mut held = inner.clone();
    for level in cx.depth().0..inner.depth().0 {
        let lvl = Lvl(level);
        if held.closedness(lvl) != Closedness::ByType {
            continue;
        }
        let closed = match kind {
            Some(Kind::Erased) => true,
            Some(Kind::Tracked) => match held.at_level(lvl).map(|local| local.ty.clone()) {
                Some(ty) => class::class_of(kernel, &held, &ty)? == class::Class4::Many,
                None => false,
            },
            Some(Kind::Runs) | None => false,
        };
        if closed {
            held = held.with_closedness(lvl, Closedness::Closed);
        }
    }
    Ok(held)
}

/// The type of a function written in place, a lambda or a local function,
/// with the class of the function type it is checked against: its own type
/// takes the class from its result, and `ghost function` or a function type
/// that runs is said where it is expected (`lang.md` 2.5). Any other type
/// comes back as it is.
fn function_class<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    term: TermId,
    found: Value,
    expected: &Value,
) -> Result<Value, Refusal> {
    let written_here = matches!(kernel.store.term(term), Some(Term::Lam(..) | Term::Fix(..)));
    if !written_here {
        return Ok(found);
    }
    let expected = whnf(kernel, expected)?;
    let ValueKind::Pi(_, _, class) = expected.kind() else {
        return Ok(found);
    };
    let normal = whnf(kernel, &found)?;
    match normal.kind() {
        ValueKind::Pi(telescope, closure, PiClass::Computed) if *class != PiClass::Computed => Ok(
            Value::new(ValueKind::Pi(telescope.clone(), closure.clone(), *class)),
        ),
        _ => Ok(found),
    }
}

/// True when a value of type `found` may stand where `expected` is asked for.
fn fits<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    found: &Value,
    expected: &Value,
    at: Origin,
) -> Result<bool, Refusal> {
    kernel.cache.place = at;
    crate::conv::fits_in(kernel, cx, found, expected)
}

/// The type of `ap(family, left, right, equal)`, the proof that a family of
/// types gives equal types at equal values (`lang.md` 1.5): `family` is a
/// function of one binder `x: T` to a sort `S`, `left` and `right` are
/// values of `T`, and `equal` proves `Equal(T, left, right)`; `ap` proves
/// `Equal(S, family(left), family(right))`. The equality at `S` is the
/// primitive one at every level, so it asks no level of its own. Every part
/// stands erased.
///
/// # Cost
///
/// The typing of the four parts, one `whnf` of the type of `family`, one
/// opening of its result under a fresh variable, and one application of it
/// to each side.
fn ap_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    range: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let &[family, left, right, eq] = kernel.store.terms(range) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(eq_former) = kernel.signature.builtins().type_con(Known::PreludeEqual) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let erased = cx.erased();
    let family_ty = type_of(kernel, &erased, family)?;
    let family_ty = whnf(kernel, &family_ty)?;
    let ValueKind::Pi(telescope, closure, _) = family_ty.kind() else {
        return Err(kernel.refuse_at(family, Why::Mismatch));
    };
    let list = binders(kernel, telescope, at)?;
    let [binder] = list.as_slice() else {
        return Err(kernel.refuse_at(family, Why::Mismatch));
    };
    let of = binder_type(kernel, telescope, binder, &[])?;
    let var = eval::fresh(cx.depth(), 1);
    let sort = open(kernel, closure, &var, at)?;
    let sort = whnf(kernel, &sort)?;
    if !matches!(sort.kind(), ValueKind::Sort(..)) {
        return Err(kernel.refuse_at(family, Why::Mismatch));
    }
    check(kernel, &erased, left, &of)?;
    check(kernel, &erased, right, &of)?;
    let (left, right) = (
        eval(kernel, cx.env(), left)?,
        eval(kernel, cx.env(), right)?,
    );
    let owed = Value::new(ValueKind::type_con(
        eq_former,
        [of, left.clone(), right.clone()].into_iter().collect(),
    ));
    check(kernel, &erased, eq, &owed)?;
    let family = eval(kernel, cx.env(), family)?;
    let at_left = eval::apply(kernel, &family, vec![left], at)?;
    let at_right = eval::apply(kernel, &family, vec![right], at)?;
    Ok(Value::new(ValueKind::type_con(
        eq_former,
        [sort, at_left, at_right].into_iter().collect(),
    )))
}

/// The type of `cast(A, B, e, x)` (`lang.md` 1.5): `A` and `B` are types,
/// `e` proves `Equal(A, B)` at the sort of `A`, and `x` is a value of `A`; the
/// cast is a value of `B`. The types and the proof stand erased.
fn cast_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    range: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(parts) = eval::cast_parts(kernel.store, range) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(eq) = kernel.signature.builtins().type_con(Known::PreludeEqual) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let erased = cx.erased();
    let level = is_type(kernel, &erased, parts.from)?;
    is_type(kernel, &erased, parts.to)?;
    let from = eval(kernel, cx.env(), parts.from)?;
    let to = eval(kernel, cx.env(), parts.to)?;
    let sort = Value::new(ValueKind::Sort(level, SortClass::Any));
    let owed = Value::new(ValueKind::type_con(
        eq,
        [sort, from.clone(), to.clone()].into_iter().collect(),
    ));
    check(kernel, &erased, parts.eq, &owed)?;
    check(kernel, cx, parts.value, &from)?;
    Ok(to)
}

/// The level of `term` as a type: its type is a `Sort` (`Why::Mismatch`
/// else).
///
/// # Cost
///
/// One [`type_of`] of `term` and one [`crate::eval::whnf`] of the result.
///
/// # Called by
///
/// [`crate::typing::type_of_term`], [`crate::typing::open_binder`],
/// [`crate::typing::app_type`], `crate::forms::closed_value_type`,
/// [`crate::statics::check_cell`].
pub(crate) fn is_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<Level, Refusal> {
    let ty = type_of(kernel, cx, term)?;
    match whnf(kernel, &ty)?.kind() {
        ValueKind::Sort(level, _) => Ok(*level),
        _ => Err(kernel.refuse_at(term, Why::Mismatch)),
    }
}

/// `Type` at a level of its own, at least each of `levels`: the least upper
/// bound, as the level graph states it (`lang.md` 1.4).
fn sort_above<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    levels: &[(Level, Origin)],
    at: Origin,
) -> Value {
    let upper = kernel.levels.fresh();
    for &(level, from) in levels {
        let from = if from.is_checker() { at } else { from };
        kernel.levels.at_most(level, upper, kernel.global, from);
    }
    Value::new(ValueKind::Sort(upper, SortClass::Any))
}

/// Goes under the binders of a telescope: each binder's type is a type under
/// the ones before it, in an erased position, and fits what is written at its
/// head (`lang.md` 1.2). It gives the context with the binders in scope, in
/// the position of `cx`, and the level of each type. `kind` is the kind of
/// the function whose binders they are: an erased function holds every
/// binder at `ghost`, and a tracked one those declared `free`, and a binder held at
/// `ghost` is no runtime variable. `of` says whether they are the binders of a
/// function or the fields of a type.
fn open_telescope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: TelescopeId,
    kind: Kind,
    of: Binds,
    at: Origin,
) -> Result<(Context, Vec<(Level, Origin)>), Refusal> {
    open_telescope_called(kernel, cx, (telescope, &[]), kind, of, at)
}

/// [`open_telescope`], where `called` says which binders the type of the
/// function calls through (`crate::action::called_through`): such a binder
/// held in the program, whose type takes and gives nothing used once, is a
/// function value whose calls are terms (rule 6 of `lang.md` 1.3).
fn open_telescope_called<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    (telescope, called): (TelescopeId, &[bool]),
    kind: Kind,
    of: Binds,
    at: Origin,
) -> Result<(Context, Vec<(Level, Origin)>), Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = list.to_vec();
    let mut inner = cx.clone();
    let mut levels = Vec::with_capacity(list.len());
    for (at_binder, binder) in list.into_iter().enumerate() {
        let calls = called.get(at_binder).copied().unwrap_or(false);
        let (level, next) = open_binder(kernel, &inner, &binder, kind, (of, calls))?;
        levels.push((level, place(kernel, binder.ty)));
        inner = next;
    }
    Ok((inner, levels))
}

/// One binder of [`open_telescope`]: checks that its type is a type in `cx`,
/// and gives its level and `cx` under it.
fn open_binder<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    binder: &Binder,
    kind: Kind,
    (of, calls): (Binds, bool),
) -> Result<(Level, Context), Refusal> {
    let level = is_type(kernel, &cx.erased(), binder.ty)?;
    let ty = eval(kernel, cx.env(), binder.ty)?;
    class::check_written(kernel, cx, binder.written, &ty, place(kernel, binder.ty))?;
    // A key and a ghost are no runtime variables (`lang.md` 2.15).
    // A binder is held as its function holds it (`lang.md` 1.2): every
    // one at `ghost` in an erased function; in a tracked one, one declared
    // `free` at `ghost` and the others `tracked`; in one that runs, as declared.
    let counted = class::counting(kernel, cx, binder.written, &ty)?;
    let (held_at_zero, held_tracked) = match kind {
        Kind::Runs => (false, counted == Class::Tracked),
        Kind::Erased => (true, false),
        Kind::Tracked => (counted == Class::Many, counted != Class::Many),
    };
    // No value of a function type with a binder chosen at compile time
    // is in the program: a binder of a function that runs holds one only
    // as a key, or at `ghost` (`lang.md` 2.15).
    if of != Binds::Fields
        && kind == Kind::Runs
        && !binder.key
        && matches!(counted, Class::One | Class::Many)
        && formation::holds_choice(kernel, cx, &ty)?
    {
        return Err(held_choice(
            kernel,
            place(kernel, binder.ty),
            Some(binder.ty),
        ));
    }
    let closedness = if binder.key {
        Closedness::Key
    } else if binder.written == Written::Ghost || held_at_zero {
        Closedness::Closed
    } else if calls
        && kind == Kind::Runs
        && matches!(counted, Class::One | Class::Many)
        && !class::takes_or_gives_once_in(kernel, cx, &ty)?
    {
        Closedness::Called
    } else {
        Closedness::ByType
    };
    let local = Local {
        ty,
        definition: None,
    };
    let mut inner = cx.push_as(local, closedness);
    if held_tracked {
        inner = inner.last_held_tracked();
    }
    // A binder of a function type that runs, held in the program, is no
    // ghost in the type either: a call given it there is a term only if it
    // is one in the body (rule 6 of `lang.md` 1.3).
    if of == Binds::FunctionType
        && kind == Kind::Runs
        && !binder.key
        && binder.written != Written::Ghost
        && matches!(counted, Class::One | Class::Many)
    {
        inner = inner.last_held_in_program();
    }
    Ok((level, inner))
}

/// What the binders [`open_telescope`] goes under belong to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binds {
    /// The binders of a function written in place, a lambda or a local
    /// function: in an erased position it never runs, so each is held at
    /// `ghost` there.
    Function,
    /// The binders of a function type: a value of it may run, so a binder
    /// of one that runs is held as declared, wherever the type stands.
    FunctionType,
    /// The fields of a `type` or of a tuple type, or the parameters and
    /// indices of a type former.
    Fields,
}

/// Refuses a lambda or a local function that runs, of the binders
/// `telescope` under `cx`, with a binder chosen at compile time: a key, a
/// `Type` binder or a binder of a family of types (`lang.md` 2.15). It is
/// compiled with the definition it stands in, so nothing could choose: such
/// a function is written at the top level. One in an erased position, as
/// the argument of a binder held at `ghost`, is no value of the program and is
/// compiled nowhere. The lambda that is the value of a
/// definition at the top level is that definition, and so is the local
/// function `restated` names, whose choices are the definition's (see
/// [`restates_definition`]). In a function the checker runs a binder
/// written `constant T` is no key.
fn written_in_place<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: TelescopeId,
    kind: Kind,
    restated: Option<FixId>,
    at: Origin,
) -> Result<(), Refusal> {
    // A function in an erased position is no value of the program, so
    // nothing of it is compiled.
    let erased = cx.position() == Position::Erased;
    if kind != Kind::Runs || erased || is_definition_value(kernel, telescope) {
        return Ok(());
    }
    let keys = !kernel.signature.runs_in_checker(kernel.global);
    let binders = Telescope::of_term(cx.env().clone(), telescope);
    let chosen = formation::chosen(kernel, cx, &binders, keys)?;
    if chosen.is_empty() {
        return Ok(());
    }
    if let Some(id) = restated
        && restates_definition(kernel, id, &chosen)
    {
        return Ok(());
    }
    // The error stands at the first binder that chooses (`lang.md` 2.15).
    let first = chosen
        .first()
        .and_then(|&place| kernel.store.telescope(telescope)?.get(place).copied());
    let Some(binder) = first else {
        return Err(kernel.refuse(at, Why::Chosen));
    };
    let reason = match (binder.key, kernel.store.term(binder.ty)) {
        (true, _) => ON_NO_DEFINITION_KEY,
        (false, Some(Term::Pi(..))) => ON_NO_DEFINITION_FAMILY,
        (false, _) => ON_NO_DEFINITION_TYPE,
    };
    // A type the checker wrote has no place: the function stands for it.
    let here = match place(kernel, binder.ty) {
        found if found.is_checker() => at,
        found => found,
    };
    let error = CheckError::new(here, CheckCode::ChosenOnNoDefinition)
        .with("type", Datum::Term(binder.ty))
        .with("reason", Datum::Text(reason))
        .under(cx.depth().0);
    Err(kernel.refuse_with(here, Why::Chosen, error))
}

/// LUS4021 at `at`: a call that is no term stands where no code is (rule 6
/// of `lang.md` 1.3), with what it names and what the writer can do.
pub(crate) fn action_refused<S: Terms>(
    kernel: &Kernel<'_, S>,
    at: Origin,
    data: Vec<(&'static str, Datum)>,
    note: &'static str,
) -> Refusal {
    let mut error = CheckError::new(at, CheckCode::ActionNotInCode);
    for (key, datum) in data {
        error = error.with(key, datum);
    }
    kernel.refuse_with(at, Why::Action, error.note(note))
}

/// What LUS4021 says of a key given an action its type does not show.
const KEY_HOLDS_NO_ACTION: &str = "inside the body a key is a closed value, and a call through it \
     is a term: give it a definition or a lambda that runs no action, or pass the function as a \
     binder that is no key";

/// What LUS4021 says of what is given to a binder the type of its callee
/// calls through.
const CALLED_IN_A_TYPE: &str = "the type of the callee calls through this binder, so what it is \
     given stands in that type: give a definition or a lambda that runs no action, or a binder \
     whose own type calls through it";

/// What LUS4021 says of an action called from a tracked function
/// (`lang.md` 1.2).
pub(crate) const NO_CODE_HERE: &str = "a tracked function emits no code, so nothing in it runs \
     an action: it calls tracked functions only";

/// What LUS4021 says of a call that is no term where no code is.
pub(crate) const CODE_ONLY: &str = "a call that is no term stands in code only: bind it where the \
     program runs, and name what it gives";

/// What LUS2018 says of a lambda or a local function with a key.
const ON_NO_DEFINITION_KEY: &str = "a key stands on a definition at the top level or a \
     declared function, which is compiled once per value: write this function at the top level";

/// What LUS2018 says of a lambda or a local function with a `Type` binder.
const ON_NO_DEFINITION_TYPE: &str = "a `Type` binder of a function that runs stands on a \
     definition at the top level or a declared function, which is compiled once per type: \
     write this function at the top level";

/// What LUS2018 says of a lambda or a local function with a binder of a
/// family of types.
const ON_NO_DEFINITION_FAMILY: &str = "a binder of a family of types of a function that runs \
     stands on a definition at the top level or a declared function, which is compiled once \
     per family: write this function at the top level";

/// What LUS2018 says of a binder, a result or a binding in the program whose
/// type holds a function type with a binder chosen at compile time.
const IN_THE_PROGRAM: &str = "a function type with a binder chosen at compile time has no \
     value in the program, since a call through a function value has no definition to copy: \
     hold it at `ghost`, or take it as a key";

/// LUS2018 at `at`, for a type in the program that holds a function type
/// with a binder chosen at compile time (`lang.md` 2.15).
fn held_choice<S: Terms>(kernel: &Kernel<'_, S>, at: Origin, ty: Option<TermId>) -> Refusal {
    let mut error = CheckError::new(at, CheckCode::ChosenOnNoDefinition);
    if let Some(ty) = ty {
        error = error.with("type", Datum::Term(ty));
    }
    error = error.with("reason", Datum::Text(IN_THE_PROGRAM));
    kernel.refuse_with(at, Why::Chosen, error)
}

/// True when the local function `id` makes each choice of the definition
/// being checked again, and no other: the call of it is the whole body of
/// the lambda that is the definition's value, at each place in `chosen` it
/// is given the definition's binder at that place, and each call of its own
/// name passes that binder on unchanged. It is compiled once per instance
/// of the definition, as its body is (`lang.md` 2.15). The function that
/// carries a fuel the checker infers is of this form: it takes the binders
/// of the definition and the fuel after them (2.8, 2.14).
fn restates_definition<S: Terms>(kernel: &Kernel<'_, S>, id: FixId, chosen: &[usize]) -> bool {
    let store = kernel.store;
    let Some(Term::Lam(outer, body)) = kernel
        .signature
        .global(kernel.global)
        .and_then(|decl| decl.body())
        .and_then(|body| store.term(body))
    else {
        return false;
    };
    let Some(Term::App(head, args)) = store.term(body) else {
        return false;
    };
    if store.term(head) != Some(Term::Fix(id)) {
        return false;
    }
    let outer = store.telescope_len(outer) as usize;
    let args = store.terms(args);
    // The binder at `place` of the definition, read right under its lambda.
    let given = |place: usize| {
        place < outer
            && args.get(place).and_then(|&arg| store.term(arg))
                == Some(Term::Var(Ix((outer - 1 - place) as u32)))
    };
    if !chosen.iter().all(|&place| given(place)) {
        return false;
    }
    let Some(data) = store.fix_data(id) else {
        return false;
    };
    passed_on_unchanged(kernel, data.body, data.telescope, chosen)
}

/// True when each call, in `body`, of the name of the local function of
/// the binders `telescope` gives each binder at a place of `chosen` the
/// binder itself. The body stands under the binders and then the name.
fn passed_on_unchanged<S: Terms>(
    kernel: &Kernel<'_, S>,
    body: TermId,
    telescope: TelescopeId,
    chosen: &[usize],
) -> bool {
    let store = kernel.store;
    let count = store.telescope_len(telescope);
    // Each term with how many binders past the body it stands under.
    let mut todo = vec![(body, 0u32)];
    while let Some((at, under)) = todo.pop() {
        let Some(term) = store.term(at) else {
            return false;
        };
        if let Term::App(head, args) = term
            && store.term(head) == Some(Term::Var(Ix(under)))
        {
            let args = store.terms(args);
            let same = chosen.iter().all(|&place| {
                let own = Ix(under + count - place as u32);
                args.get(place).and_then(|&arg| store.term(arg)) == Some(Term::Var(own))
            });
            if !same {
                return false;
            }
        }
        let Ok(children) = lus_term::children::children(store, kernel.signature, term) else {
            return false;
        };
        todo.extend(
            children
                .iter()
                .map(|child| (child.term, under + child.binders)),
        );
    }
    true
}

/// Refuses a result in the program, of a function of kind `kind`, whose type
/// `result` holds a function type with a binder chosen at compile time
/// (`lang.md` 2.15): no value of one is in the program.
fn gives_no_choice<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    result: &Value,
    kind: Kind,
    at: Origin,
) -> Result<(), Refusal> {
    if kind != Kind::Runs {
        return Ok(());
    }
    let in_program = !matches!(
        class::class_of(kernel, cx, result)?,
        class::Class4::Zero | class::Class4::Tracked | class::Class4::Absent
    );
    if in_program && formation::holds_choice(kernel, cx, result)? {
        return Err(held_choice(kernel, at, None));
    }
    Ok(())
}

/// True when `telescope` is the one the lambda that is the value of the
/// global being checked opens: the binders of a definition at the top level.
fn is_definition_value<S: Terms>(kernel: &Kernel<'_, S>, telescope: TelescopeId) -> bool {
    let store = kernel.store;
    kernel
        .signature
        .global(kernel.global)
        .and_then(|decl| decl.body())
        .is_some_and(
            |body| matches!(store.term(body), Some(Term::Lam(first, _)) if first == telescope),
        )
}

/// True when `telescope` is the one the declared type of the global being
/// checked opens, and its result is written `constant U`: a function the
/// checker runs, whose result is no value of the program (`lang.md` 2.15).
fn gives_const<S: Terms>(kernel: &Kernel<'_, S>, telescope: TelescopeId) -> bool {
    let id = kernel.global;
    let store = kernel.store;
    kernel.signature.runs_in_checker(id)
        && kernel.signature.global(id).is_some_and(
            |decl| matches!(store.term(decl.ty), Some(Term::Pi(first, _, _)) if first == telescope),
        )
}

// ---- the rules ------------------------------------------------------------------

/// A global's declared type, evaluated closed. A definition with no body yet
/// is `Why::NoBody`; an `external` and an `axiom` have none by nature.
///
/// # Cost
///
/// One lookup of the declaration; the type is evaluated at the first mention in
/// the run and kept, so every other mention clones a value.
///
/// # Called by
///
/// [`crate::typing::type_of_term`], `crate::forms::constant_type`,
/// `crate::strict::Machine::call_global`.
pub(crate) fn global_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    written: lus_term::term::Range<lus_term::ids::TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if decl.kind == GlobalKind::Def && decl.lacks_body() {
        return Err(kernel.refuse(at, Why::NoBody));
    }
    eval::mention_type(kernel, id, written, at)
}

/// The `Pi` of a type former's parameters and indices to `Type` at its level,
/// or that `Type` itself when it takes nothing.
fn type_con_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    instance: &crate::value::Instance,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let (params, indices, level) = (decl.own_params, decl.own_indices, decl.own_level);
    let count = kernel.store.telescope_len(params) + kernel.store.telescope_len(indices);
    let (env, _) = eval::former_at(kernel, id, instance, at)?;
    let node = eval::level_in(kernel, &env, level);
    let sort = Value::new(ValueKind::Sort(node, SortClass::Any));
    if count == 0 {
        return Ok(sort);
    }
    let first = kernel.cache.placeholders(count);
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env,
            id: params,
            rest: Some(indices),
            implicit_first: false,
            made: None,
        },
        Closure::Value {
            first,
            count,
            value: sort,
        },
        PiClass::Computed,
    )))
}

/// The `Pi` of the parameters of a constructor's type and of its fields, to
/// the type applied to the parameters and the constructor's result indices;
/// or that type itself when there is nothing to take. The parameters are
/// erased and implicit, since a constructor never writes them (`lang.md`
/// 2.3).
/// Refuses a value of type `made`, of class `linear` or `tracked`, that the
/// constructor `ctor` makes where it is not visible: such a value comes out
/// of a function of the module of its type, and of nothing else (`lang.md`
/// 4.1). The `Device` of a declared value is the one value the checker
/// makes outside `device.lus` (4.2).
fn made_where_seen<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ctor: CtorId,
    made: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.ctor(ctor).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let here = kernel.signature.module(kernel.global);
    if decl.visible.from(here) || kernel.signature.value_of_device(kernel.global).is_some() {
        return Ok(());
    }
    match crate::class::class_of(kernel, cx, made)? {
        crate::class::Class4::One | crate::class::Class4::Tracked => {
            Err(kernel.refuse(at, Why::Hidden))
        }
        _ => Ok(()),
    }
}

fn ctor_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: CtorId,
    instance: &crate::value::Instance,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let params = store.telescope_len(owner.own_params);
    let owner_params = owner.own_params;
    let count = params + store.telescope_len(decl.own_fields);
    let first = eval::placeholders(kernel, count, at)?;
    let vars: Vec<Value> = (0..count)
        .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
        .collect();
    let (root, instance) = eval::former_at(kernel, decl.type_con, instance, at)?;
    let env = root.extend(&vars);
    let mut args: Vec<Value> = vars.iter().take(params as usize).cloned().collect();
    for &index in store.terms(decl.own_result_indices) {
        args.push(eval(kernel, &env, index)?);
    }
    let result = Value::new(ValueKind::TypeCon(decl.type_con, args.into(), instance));
    if count == 0 {
        return Ok(result);
    }
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env: root,
            id: owner_params,
            rest: Some(decl.own_fields),
            implicit_first: true,
            made: None,
        },
        Closure::Value {
            first,
            count,
            value: result,
        },
        PiClass::Computed,
    )))
}

/// How deep the fields of a local are read for the facts `Objective` they
/// hold: a record of records of facts is read this far.
const FACT_DEPTH: u32 = 4;

/// Refuses a lambda or a local function, the node `node` in `cx`, that
/// mentions a variable of `cx` whose type is not objective, whatever its
/// class (`lang.md` 2.5, 3.8). What is captured is held at `ghost`, so a token
/// in it counts as objective. What `Objective` does not decide by looking
/// is read from the facts in scope: the variables of type `Objective(X)`,
/// and the fields of that type of the variables in scope. A type found
/// capturable under the same locals in the check of the same global is not
/// judged again ([`LocalFacts`]).
/// `body` is the body of the function, with the binders it stands under,
/// where a refusal names the local captured.
fn objective_captures<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    node: Term,
    body: (TermId, u32),
    at: Origin,
) -> Result<(), Refusal> {
    // With no local in `cx` there is nothing to mention: a function at the
    // top level captures nothing, and its body is not walked for it.
    if kernel.in_evidence > 0 || cx.depth() == Lvl(0) {
        return Ok(());
    }
    let mut named = BTreeSet::new();
    captured_paths(kernel, node, 0, &mut named, &mut FxSet::default())?;
    let mut facts: Option<Vec<Value>> = None;
    for (ix, path) in named {
        let Some(lvl) = Lvl::of_index(cx.depth(), Ix(ix)) else {
            continue;
        };
        let Some((ty, fields)) = path_type(kernel, cx, lvl, &path)? else {
            continue;
        };
        if kernel.local_facts.was_captured(kernel.global, &ty, cx) {
            continue;
        }
        let facts = match &mut facts {
            Some(facts) => facts,
            None => facts.insert(facts_in_scope(kernel, cx)?),
        };
        if !crate::objective::captured(kernel, cx, &ty, facts)? {
            // The error stands at the mention the source wrote, and points at
            // the function; a mention the checker made, inside a hole, stands
            // at the function itself.
            let mention = first_mention(kernel, body.0, body.1, lvl);
            let here = mention.unwrap_or(at);
            let part = type_head(kernel, &ty, body)?;
            // A former or a definition at the head is known not to be
            // objective; a variable of a type is not decided.
            let objective = match part {
                Some(Datum::Local(..)) | None => "not decided",
                Some(_) => "no",
            };
            let mut error = CheckError::new(here, CheckCode::CapturesAFact)
                .with("variable", Datum::Local(body.0, lvl.0))
                .with("objective", Datum::Text(objective))
                .under(body.1);
            if let Some(part) = part {
                error = error.with("part", part);
            }
            if let Some((first, rest)) = fields.split_first() {
                error = error.with("field", Datum::Path(*first, rest.to_vec()));
            }
            if mention.is_some() {
                error = error.at(at, "the function that captures it");
            }
            return Err(kernel.refuse_with(here, Why::Subjective, error));
        }
        kernel.local_facts.keep_captured(ty, cx);
    }
    Ok(())
}

/// What LUS4028 names as the part of a type that is not known to be
/// objective: the former or the definition at its head, or the local, of
/// those in scope at `body`, that it is.
fn type_head<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    body: (TermId, u32),
) -> Result<Option<Datum>, Refusal> {
    Ok(match whnf(kernel, ty)?.kind() {
        ValueKind::TypeCon(id, ..) => Some(Datum::TypeCon(*id)),
        ValueKind::Global(id, ..) => Some(Datum::Global(*id)),
        ValueKind::Var(lvl, ..) => Some(Datum::Local(body.0, lvl.0)),
        _ => None,
    })
}

/// Where the source first mentions the local at `lvl` in `body`, which
/// stands under `under` binders: the place of the first variable that names
/// it, when the source wrote one.
fn first_mention<S: Terms>(
    kernel: &Kernel<'_, S>,
    body: TermId,
    under: u32,
    lvl: Lvl,
) -> Option<Origin> {
    let mut todo = vec![(body, under)];
    let mut seen = FxSet::default();
    while let Some((term, depth)) = todo.pop() {
        if !seen.insert((term, depth)) {
            continue;
        }
        let node = kernel.store.term(term)?;
        if let Term::Var(ix) = node
            && Lvl::of_index(Lvl(depth), ix) == Some(lvl)
        {
            match kernel.store.origin(term) {
                Some(origin) if !origin.is_checker() => return Some(origin),
                _ => continue,
            }
        }
        let children = lus_term::children::children(kernel.store, kernel.signature, node).ok()?;
        let mut found: Vec<_> = children
            .into_iter()
            .map(|child| (child.term, depth.saturating_add(child.binders)))
            .collect();
        found.reverse();
        todo.extend(found);
    }
    None
}

/// The paths of the scope that the node `node`, standing under `under`
/// binders of its own, mentions: each a de Bruijn index counted from the
/// scope and the fields read off it. A lambda that mentions `v.count`
/// captures that field and not `v` (`lang.md` 2.10).
fn captured_paths<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    node: Term,
    under: u32,
    out: &mut BTreeSet<(u32, Vec<u32>)>,
    seen: &mut FxSet<(TermId, u32)>,
) -> Result<(), Refusal> {
    let store = kernel.store;
    if let Some((ix, path)) = path_of(kernel, node)? {
        if let Some(outer) = ix.checked_sub(under) {
            out.insert((outer, path));
        }
        return Ok(());
    }
    // A decided hole mentions what its goal and the hypotheses it holds
    // mention, and nothing else of the scope (`lang.md` 2.5): an argument
    // for a local of the hole that neither names is no mention, and one
    // whose fields alone they name is a mention of those fields.
    if let Term::App(head, args) = node
        && let Some(Term::Decided(id)) = store.term(head)
    {
        let args = store.terms(args).to_vec();
        let held = held_paths(kernel, id, args.len())?;
        for (number, arg) in args.into_iter().enumerate() {
            let Some(term) = store.term(arg) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let paths = match &held {
                Some(held) => match held.get(&number) {
                    Some(paths) => Some(paths),
                    None => continue,
                },
                None => None,
            };
            let given = path_of(kernel, term)?;
            if let (Some(paths), Some((ix, base))) = (paths, given)
                && !paths.contains(&Vec::new())
            {
                if let Some(outer) = ix.checked_sub(under) {
                    for path in paths {
                        out.insert((outer, base.iter().chain(path).copied().collect()));
                    }
                }
                continue;
            }
            if !seen.insert((arg, under)) {
                continue;
            }
            enter(kernel, Origin::CHECKER)?;
            let walked = captured_paths(kernel, term, under, out, seen);
            leave(kernel);
            walked?;
        }
        return Ok(());
    }
    // A mention in a type position is no capture (`lang.md` 2.5): a type
    // states, and only a term the body holds is used as a proof.
    let mut children = Vec::new();
    let read = lus_term::children::term_children(store, kernel.signature, node, &mut |child| {
        children.push(child)
    });
    if read.is_err() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    for child in children {
        let deeper = under.saturating_add(child.binders);
        if !seen.insert((child.term, deeper)) {
            continue;
        }
        let Some(term) = store.term(child.term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        enter(kernel, Origin::CHECKER)?;
        let walked = captured_paths(kernel, term, deeper, out, seen);
        leave(kernel);
        walked?;
    }
    Ok(())
}

/// The variable the node `node` is, or reads fields of, by its de Bruijn
/// index, with the fields read off it in order.
fn path_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    node: Term,
) -> Result<Option<(u32, Vec<u32>)>, Refusal> {
    let store = kernel.store;
    let mut path = Vec::new();
    let mut at = node;
    while let Term::Proj(base, field, _) = at {
        path.push(field);
        match store.term(base) {
            Some(next) => at = next,
            None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
        }
    }
    let Term::Var(ix) = at else {
        return Ok(None);
    };
    path.reverse();
    Ok(Some((ix.0, path)))
}

/// The paths a decided hole names of each of its locals, by the number of
/// the local.
pub(crate) type Held = BTreeMap<usize, BTreeSet<Vec<u32>>>;

/// What a decided hole `id`, applied to `count` arguments, names of each of
/// its locals, by the number of the local: the paths its conclusion and
/// its hypotheses name, the empty one for the whole local, and what the
/// type of a local named names in turn. `None` where the goal is no `Pi`
/// over `count` locals, and every argument is read whole.
fn held_paths<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    count: usize,
) -> Result<Option<Held>, Refusal> {
    // A goal is closed, so what it names of its locals is read once: a hole
    // inside another hole's goal is met again at every lambda around both.
    if let Some((known, reads)) = kernel.cache.held.get(&(id, count))
        && lus_term::read_set::replay(reads)
    {
        return Ok(known.clone());
    }
    let (found, reads) = lus_term::read_set::capture(|| read_held_paths(kernel, id, count));
    let found = found?;
    kernel
        .cache
        .held
        .insert((id, count), (found.clone(), reads));
    Ok(found)
}

/// [`held_paths`], read from the goal.
fn read_held_paths<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    count: usize,
) -> Result<Option<Held>, Refusal> {
    let store = kernel.store;
    let Some(data) = store.decided(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(Term::Pi(telescope, result, _)) = store.term(data.goal) else {
        return Ok(None);
    };
    let Some(binders) = store.telescope(telescope) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if binders.len() != count {
        return Ok(None);
    }
    let types: Vec<TermId> = binders.iter().map(|binder| binder.ty).collect();
    // The paths `term`, under the first `under` locals, names of them.
    let named = |kernel: &mut Kernel<'_, S>, term: TermId, under: usize| {
        let Some(node) = store.term(term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let mut found = BTreeSet::new();
        captured_paths(kernel, node, 0, &mut found, &mut FxSet::default())?;
        Ok(found
            .into_iter()
            .filter_map(|(ix, path)| {
                let number = under
                    .checked_sub(1)?
                    .checked_sub(usize::try_from(ix).ok()?)?;
                Some((number, path))
            })
            .collect::<Vec<(usize, Vec<u32>)>>())
    };
    let mut held = Held::new();
    let mut waiting = named(kernel, result, count)?;
    for &hypothesis in store.terms(data.hypotheses) {
        waiting.extend(named(kernel, hypothesis, count)?);
    }
    let mut typed = BTreeSet::new();
    while let Some((number, path)) = waiting.pop() {
        held.entry(number).or_default().insert(path);
        if typed.insert(number)
            && let Some(&ty) = types.get(number)
        {
            waiting.extend(named(kernel, ty, number)?);
        }
    }
    Ok(Some(held))
}

/// The type of the path `path` of the local at `lvl` in `cx`: the type of
/// the local, then of each field read off it. `None` where a step reads a
/// field of what is no record. With it, the name of each field of `path`.
fn path_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    lvl: Lvl,
    path: &[u32],
) -> Result<Option<(Value, Vec<lus_term::ids::Name>)>, Refusal> {
    let Some(mut ty) = cx.at_level(lvl).map(|local| local.ty.clone()) else {
        return Ok(None);
    };
    let mut value = Value::var(lvl);
    let mut names = Vec::with_capacity(path.len());
    for &field in path {
        let normal = whnf(kernel, &ty)?;
        let telescope = match normal.kind() {
            ValueKind::TupleTy(telescope, _) => telescope.clone(),
            ValueKind::TypeCon(id, args, instance) => {
                let store = kernel.store;
                let base = eval::former_env(kernel, *id, instance);
                let Some(decl) = kernel.signature.type_con(*id) else {
                    return Ok(None);
                };
                let &[only] = decl.ctors.as_slice() else {
                    return Ok(None);
                };
                let count = store.telescope_len(decl.own_params) as usize;
                let (Some(params), Some(fields)) = (
                    args.get(..count),
                    kernel.signature.ctor(only).map(|data| data.own_fields),
                ) else {
                    return Ok(None);
                };
                Telescope::of_term(base.extend(params), fields)
            }
            _ => return Ok(None),
        };
        let list = eval::binders(kernel, &telescope, Origin::CHECKER)?;
        let Some(binder) = list.get(field as usize) else {
            return Ok(None);
        };
        names.push(binder.name);
        let mut before = Vec::with_capacity(field as usize);
        for number in 0..field {
            before.push(eval::project(kernel, &value, number, Origin::CHECKER)?);
        }
        ty = eval::binder_type(kernel, &telescope, binder, &before)?;
        value = eval::project(kernel, &value, field, Origin::CHECKER)?;
    }
    Ok(Some((ty, names)))
}

/// The types of the locals of `cx`, and of their fields, as far as
/// `FACT_DEPTH`: where `Objective` looks for the facts it does not decide.
fn facts_in_scope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
) -> Result<Vec<Value>, Refusal> {
    if kernel.local_facts.global != Some(kernel.global) {
        kernel.local_facts = LocalFacts {
            global: Some(kernel.global),
            ..LocalFacts::default()
        };
    }
    let mut out = Vec::new();
    for lvl in 0..cx.depth().0 {
        let Some(ty) = cx.at_level(Lvl(lvl)).map(|local| local.ty.clone()) else {
            continue;
        };
        let key = (Lvl(lvl), ty.address());
        if let Some((_, facts)) = kernel.local_facts.by_local.get(&key) {
            out.extend_from_slice(facts);
            continue;
        }
        let mut facts = Vec::new();
        fields_of_local(kernel, &Value::var(Lvl(lvl)), &ty, FACT_DEPTH, &mut facts)?;
        out.extend_from_slice(&facts);
        kernel.local_facts.by_local.insert(key, (ty, facts));
    }
    Ok(out)
}

/// The facts of each local that [`facts_in_scope`] read in the check of one
/// global, by its level and the address of its type. They are what the
/// variable and its type give, whichever lambda asks, and the contexts of
/// one body share the type of a local, so the lambdas of a scope read each
/// local once. The type is kept with its facts, so its address is not reused
/// while the entry lives.
///
/// The types a lambda of the same global was found to capture, each under
/// the very locals it was judged under, are kept too: the facts are those of
/// the locals, so the same type under the same locals is judged alike, and a
/// lambda typed again reads none of them again.
///
/// # Invariants
///
/// `by_local` and `captured` hold what was read in the check of `global` only,
/// and are emptied when another global is checked. Each entry keeps the type
/// it was read from, and the context it was judged under, so the addresses in
/// its key are not reused while the entry is there.
#[derive(Default)]
pub(crate) struct LocalFacts {
    /// The global whose locals these are.
    global: Option<GlobalId>,
    by_local: FxMap<(Lvl, usize), (Value, Vec<Value>)>,
    captured: FxMap<CapturedKey, (Value, Context)>,
}

/// What a type judged capturable is known by: the address of the type, the
/// list of locals of the context by the addresses of its parts and its
/// length, and its position.
type CapturedKey = (usize, usize, usize, usize, Position);

impl LocalFacts {
    fn captured_key(ty: &Value, cx: &Context) -> CapturedKey {
        (
            ty.address(),
            Rc::as_ptr(&cx.entries.chunks) as usize,
            cx.entries
                .tail
                .as_ref()
                .map_or(0, |tail| Rc::as_ptr(tail) as usize),
            cx.entries.len,
            cx.position,
        )
    }

    /// Whether a lambda of `global` was found to capture `ty` under the very
    /// locals of `cx`, at its position.
    ///
    /// # Cost
    ///
    /// One lookup in a table.
    fn was_captured(&self, global: GlobalId, ty: &Value, cx: &Context) -> bool {
        self.global == Some(global)
            && self
                .captured
                .get(&Self::captured_key(ty, cx))
                .is_some_and(|(kept, under)| {
                    kept.same(ty)
                        && under.same_locals(cx)
                        && under.position == cx.position
                        && under.tracked_function == cx.tracked_function
                })
    }

    /// Keeps that a lambda may capture `ty` under the locals of `cx`.
    fn keep_captured(&mut self, ty: Value, cx: &Context) {
        self.captured
            .insert(Self::captured_key(&ty, cx), (ty, cx.clone()));
    }
}

/// `ty`, the type of `value`, and the types of the fields of `value` when
/// `ty` is a tuple type or a `type` of one constructor.
fn fields_of_local<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    ty: &Value,
    depth: u32,
    out: &mut Vec<Value>,
) -> Result<(), Refusal> {
    out.push(ty.clone());
    let Some(depth) = depth.checked_sub(1) else {
        return Ok(());
    };
    let normal = whnf(kernel, ty)?;
    let telescope = match normal.kind() {
        ValueKind::TupleTy(telescope, _) => telescope.clone(),
        ValueKind::TypeCon(id, args, instance) => {
            let store = kernel.store;
            let base = eval::former_env(kernel, *id, instance);
            let Some(decl) = kernel.signature.type_con(*id) else {
                return Ok(());
            };
            let &[only] = decl.ctors.as_slice() else {
                return Ok(());
            };
            // A field is read only where the constructor is seen (`lang.md`
            // 2.9): a fact a sealed record holds is no fact elsewhere.
            if !crate::forms::sees(kernel, only) {
                return Ok(());
            }
            let count = store.telescope_len(decl.own_params) as usize;
            let Some(params) = args.get(..count) else {
                return Ok(());
            };
            let Some(fields) = kernel.signature.ctor(only).map(|data| data.own_fields) else {
                return Ok(());
            };
            Telescope::of_term(base.extend(params), fields)
        }
        _ => return Ok(()),
    };
    let list = eval::binders(kernel, &telescope, Origin::CHECKER)?;
    let mut values = Vec::with_capacity(list.len());
    for (number, binder) in list.iter().enumerate() {
        let field_ty = eval::binder_type(kernel, &telescope, binder, &values)?;
        let field = u32::try_from(number).unwrap_or(u32::MAX);
        let field = eval::project(kernel, value, field, Origin::CHECKER)?;
        enter(kernel, Origin::CHECKER)?;
        let read = fields_of_local(kernel, &field, &field_ty, depth, out);
        leave(kernel);
        read?;
        values.push(field);
    }
    Ok(())
}

/// A function: its binders are types, its body is typed under them, and its
/// type is the `Pi` of the binders to the type of the body.
///
/// The type of the body is a value under the binders, and the kernel makes no
/// term, so the `Pi` holds that value with each binder's variable renamed to
/// one of the closure's own.
fn lam_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: TelescopeId,
    body: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let around = cx;
    let kind = cx.opens.unwrap_or(Kind::Runs);
    let asked = cx.asked.clone();
    let cx = &cx.opening(None);
    written_in_place(kernel, cx, telescope, kind, None, at)?;
    // A binder the type the lambda is checked against calls through is a
    // function value whose calls are terms (rule 6 of `lang.md` 1.3): the
    // lambda has that type, and every call of it goes through it. A lambda
    // met twice keeps what both types call through, and one typed again
    // with no type asked, as marks types the body of a function, reads
    // what its check found.
    let key = (kernel.global, telescope, body);
    let called = match asked.as_ref() {
        Some(asked) => {
            let called = asked_calls(kernel, Some(asked), telescope, at)?;
            let kept = kernel
                .lambda_calls
                .entry(key)
                .or_insert_with(|| called.clone());
            for (place, one) in kept.iter_mut().enumerate() {
                *one = *one && called.get(place).copied().unwrap_or(false);
            }
            kept.clone()
        }
        None => kernel.lambda_calls.get(&key).cloned().unwrap_or_default(),
    };
    let (inner, _) =
        open_telescope_called(kernel, cx, (telescope, &called), kind, Binds::Function, at)?;
    let inner = match kind {
        Kind::Tracked => inner.tracked_function(),
        Kind::Runs | Kind::Erased => inner,
    };
    let base = cx.depth().0;
    let count = inner.depth().0.saturating_sub(base);
    let body_ty = match array_asked(kernel, cx, (asked.as_ref(), body), count, at)? {
        Some(result) => {
            check(kernel, &inner, body, &result)?;
            result
        }
        None => type_of(kernel, &inner, body)?,
    };
    gives_no_choice(kernel, &inner, &body_ty, kind, at)?;
    let first = kernel.cache.placeholders(count);
    let map: BTreeMap<Lvl, Value> = (0..count)
        .map(|at| {
            (
                Lvl(base.saturating_add(at)),
                Value::var(Lvl(first.0.saturating_add(at))),
            )
        })
        .collect();
    let value = eval::substitute(kernel, &body_ty, &map)?;
    let function = Value::new(ValueKind::Pi(
        Telescope::of_term(cx.env().clone(), telescope),
        Closure::Value {
            first,
            count,
            value,
        },
        PiClass::Computed,
    ));
    // An erased lambda whose result is objective may mention any variable
    // of its scope, a fact of the thread included: a fact of a thread holds
    // at every view above the one it was had at, so a function to what holds
    // at every view holds at every view too (`lang.md` 2.5, 4.10). A
    // proposition is objective by its sort. The lambda is erased by the
    // class of the function type it is checked against, or else of its own
    // type. A lambda that runs does what it does at the view of the thread
    // that calls it, which need not be above the one a captured fact was
    // had at, so it captures only what is objective, whatever it gives.
    // A result whose reach does not end within the limit is not decided,
    // and such a lambda captures by the rules for the rest (2.5): the walk
    // stopping is no refusal of the program.
    let erased = match around.opens {
        Some(opens) => opens == Kind::Erased,
        None => crate::class::kind_of_function(kernel, around, &function)? == Some(Kind::Erased),
    };
    let by_result = erased
        && (crate::claims::is_claim(kernel, &inner, &body_ty)? || {
            let facts = facts_in_scope(kernel, &inner)?;
            match crate::objective::objective(kernel, &inner, &body_ty, &facts) {
                Err(refusal) if refusal.why == Why::Limit => false,
                decided => decided?,
            }
        });
    if !by_result {
        let under = around.depth().0 + kernel.store.telescope_len(telescope);
        objective_captures(
            kernel,
            around,
            Term::Lam(telescope, body),
            (body, under),
            at,
        )?;
    }
    Ok(function)
}

/// Which binders of a function the type it is given calls through, where
/// that type is a function type of as many binders whose result is a term:
/// none where it is not given one (`crate::action::called_through`).
fn asked_calls<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    asked: Option<&Value>,
    telescope: TelescopeId,
    at: Origin,
) -> Result<Vec<bool>, Refusal> {
    let Some(asked) = asked else {
        return Ok(Vec::new());
    };
    let asked = whnf(kernel, asked)?;
    let ValueKind::Pi(given, crate::value::Closure::Term { term, .. }, _) = asked.kind() else {
        return Ok(Vec::new());
    };
    if given.rest.is_some()
        || eval::binder_count(kernel, given, at)? != kernel.store.telescope_len(telescope) as usize
    {
        return Ok(Vec::new());
    }
    Ok(crate::action::called_through(kernel, given.id, *term))
}

/// The result the type a function is checked against asks of its body,
/// where the body is checked against it and not typed alone: an array,
/// whose length is read off the type, or a function written there, whose
/// binders the type may call through. `None` where no type is asked, or
/// where it is no function type of as many binders.
fn array_asked<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    (asked, body): (Option<&Value>, TermId),
    count: u32,
    at: Origin,
) -> Result<Option<Value>, Refusal> {
    let Some(asked) = asked else {
        return Ok(None);
    };
    let asked = whnf(kernel, asked)?;
    let ValueKind::Pi(telescope, closure, _) = asked.kind() else {
        return Ok(None);
    };
    let count = count as usize;
    if eval::binder_count(kernel, telescope, at)? != count {
        return Ok(None);
    }
    let vars = eval::fresh(cx.depth(), count);
    let result = eval::open(kernel, closure, &vars, at)?;
    // A function written as the body takes the result as the type it is
    // checked against, as one written where a binding gives a type does.
    if written_function(kernel, body) {
        return Ok(Some(result));
    }
    let normal = whnf(kernel, &result)?;
    Ok(matches!(normal.kind(), ValueKind::Array(..)).then_some(result))
}

/// A call: the type of the head is a `Pi` of exactly as many binders as there
/// are arguments (`Why::Arity` else), each argument checks against its
/// binder's type with the earlier arguments in it, and the type is the result
/// at the arguments.
///
/// Each argument stands in the position its binder is held at (`lang.md` 1.1,
/// 1.2): a tracked function holds its binders as the fields of a value held
/// `tracked` are, and an erased one holds every binder at `ghost`. A constructor
/// takes each field at the class it is held at where the value is built
/// (2.4). A call that is no term is refused in an erased position, and a call
/// of what runs in the body of a tracked function, which emits no code (rule
/// 6 of 1.3, 2.5).
fn app_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fun: TermId,
    args: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    // A constructor applied where a record is held holds the names it is
    // given, and the records written in its fields are held too (`lang.md`
    // 2.8). Nothing else of the call is.
    let held = cx.held && matches!(store.term(fun), Some(Term::Ctor(..)));
    let projected = cx.projected;
    let cx = &cx.unheld();
    // A decided hole applied to the locals of its site has its evidence
    // checked there, with the arguments in its goal and hypotheses, so the
    // refinements of the site count.
    let hole = match store.term(fun) {
        Some(Term::Decided(id)) => Some(id),
        _ => None,
    };
    if let Some(equation) = hole.and_then(|id| eval::equation_hole(kernel, id)) {
        return equation_proof_type(kernel, cx, equation, args, at);
    }
    // The goal of a hole is a term under the names in scope at the hole
    // (`lang.md` 3.1), and there the equalities of each `match` around it
    // are applied to the whole context (2.6). So the goal of a hole that
    // is applied is a type at its site: each binder with the argument it is
    // given for its value, as the evidence is read.
    let at_site = hole.and_then(|id| match store.decided(id).map(|data| data.goal) {
        Some(goal) => match store.term(goal) {
            Some(Term::Pi(_, body, _)) => Some((goal, body)),
            _ => None,
        },
        None => None,
    });
    let fun_ty = match (hole, at_site) {
        (Some(_), Some((goal, _))) => eval(kernel, &Env::new(), goal)?,
        (Some(id), None) => {
            let at = place(kernel, fun);
            crate::bound::as_they_are(kernel, |kernel| decided_goal(kernel, id, at))?
        }
        (None, _) if projected => type_of(kernel, &cx.projecting(), fun)?,
        (None, _) => type_of(kernel, cx, fun)?,
    };
    // A goal that is a type over its own binders is one at any arguments,
    // and is found so once. One that is a type only with what the site
    // refined is read at the site.
    let typed_once = match (hole, at_site) {
        (Some(id), Some(_)) => {
            crate::bound::as_they_are(kernel, |kernel| goal_typed_once(kernel, id))
        }
        _ => false,
    };
    let mut site = match typed_once {
        true => None,
        false => at_site.map(|(_, body)| (cx.erased(), body, Vec::new())),
    };
    // A binder of the goal that is a type over the ones before it is one at
    // any arguments, as a goal that is a type over its binders is one at
    // every site (`lang.md` 3): the binders after those are read at the site.
    let opened = match (&site, at_site) {
        (Some(_), Some((goal, _))) => scope_opened(kernel, goal),
        _ => 0,
    };
    // A proof of an equality of functions is called as the function its
    // type stands for (`lang.md` 1.5).
    let fun_ty = crate::equality::opened(kernel, cx, &fun_ty)?;
    let ValueKind::Pi(telescope, closure, _) = fun_ty.kind() else {
        return Err(kernel.refuse(at, Why::Arity));
    };
    let list = binders(kernel, telescope, at)?;
    let args = store.terms(args);
    if list.len() != args.len() {
        return Err(kernel.refuse(at, Why::Arity));
    }
    let callee = match store.term(fun) {
        Some(Term::Ctor(..)) => Callee::Builds,
        Some(Term::TypeCon(..) | Term::Decided(_)) => Callee::Other,
        _ => Callee::Function,
    };
    // The kind of the function called. A tracked one is written so. Whether
    // any other is erased or runs is read off its whole type.
    let counted = cx.position() != Position::Erased;
    let kind = match (callee, fun_ty.kind()) {
        (Callee::Function, ValueKind::Pi(_, _, PiClass::Tracked)) => Some(Kind::Tracked),
        (Callee::Function, _) => match store.term(fun) {
            Some(Term::Global(id, ..)) => class::kind_of_global(kernel, id, at)?,
            _ => class::kind_of_function(kernel, cx, &fun_ty)?,
        },
        _ => None,
    };
    let holder = match kind {
        Some(Kind::Tracked) => cx.under(Class::Tracked),
        Some(Kind::Erased) => cx.erased(),
        _ => cx.clone(),
    };
    // The binders the type of the callee calls through (rule 6 of `lang.md`
    // 1.3): what each is given stands in that type.
    let called = match (closure, telescope.rest) {
        (crate::value::Closure::Term { term, .. }, None) => {
            crate::action::called_through(kernel, telescope.id, *term)
        }
        _ => Vec::new(),
    };
    let mut values = Vec::with_capacity(args.len());
    for (number, (binder, &arg)) in list.iter().zip(args).enumerate() {
        let expected = binder_type(kernel, telescope, binder, &values)?;
        if let Some((site, _, levels)) = &mut site {
            let stands = place(kernel, binder.ty);
            if number >= opened {
                levels.push((is_type(kernel, site, binder.ty)?, stands));
            }
            class::check_written(kernel, site, binder.written, &expected, stands)?;
        }
        // A key is erased at the call, but its value is used where the
        // callee uses the key at runtime, so the argument stands in the
        // position of the class of its type (`lang.md` 2.15).
        let class = match callee {
            Callee::Builds => {
                class::field_held(kernel, cx, cx.holding(), binder.written, &expected)?
            }
            Callee::Function | Callee::Other => {
                class::counting(kernel, cx, binder.written, &expected)?
            }
        };
        let arg_cx = match held && ending::is_record(store, arg) {
            true => holder.under(class).holding_record(),
            false => holder.under(class),
        };
        // A record that holds what may not end is held by a constructor
        // where code need not end, read for its identity by a type former,
        // and the instance a key of a call that runs is built for: none of
        // these is a mention (`lang.md` 2.8).
        let held = match store.term(arg) {
            Some(Term::Global(id, written))
                if (held && ending::endless(kernel, id))
                    || (matches!(store.term(fun), Some(Term::Ctor(..)))
                        && ending::held_name(kernel, cx, fun, number, id))
                    || ((ending::forms_a_type(store, kernel.signature, fun)
                        || (binder.key && cx.position() == Position::Runtime))
                        && ending::held_argument(kernel, id)) =>
            {
                Some((id, written))
            }
            _ => None,
        };
        match held {
            Some((id, written)) => {
                let found = global_type(kernel, id, written, place(kernel, arg))?;
                if !crate::conv::conv(kernel, arg_cx.depth(), &found, &expected)? {
                    return Err(kernel.refuse_at(arg, Why::Mismatch));
                }
            }
            None => {
                let checked = check(kernel, &arg_cx, arg, &expected);
                // Where it stands erased, in the type of a token or of a
                // fact stated of one, the address of a cell of a some-type
                // stands at the full type its binder names (`lang.md` 2.10).
                // The checker writes `At` with the values where it reads
                // such an address; one that unification put in an erased
                // argument carries none yet, and they are read off the type
                // here (`compiler.md` 4.1).
                if checked.is_err()
                    && !(arg_cx.position() == Position::Erased
                        && forms::full_address(kernel, &arg_cx, arg, &expected)?)
                {
                    checked?;
                }
            }
        }
        // What a key is given in code that runs is closed, and computed as
        // `constant` is: a value form, or a `constant` that carries one
        // (`lang.md` 2.3, 2.15). A token has no value form, so it is never
        // given to a key of class `linear`. In a type or a proof every variable
        // counts `ghost`, and `constant` is not looked at there.
        if binder.key && cx.position() == Position::Runtime {
            if !is_closed(kernel, cx, arg)? {
                return Err(kernel.refuse_at(arg, Why::Key));
            }
            if !is_value_form(kernel, cx, arg, Forms::Key)? && !is_over_keys(kernel, cx, arg)? {
                return Err(kernel.refuse_at(arg, Why::Const));
            }
            // A call through a key is a term in the body: what the key holds
            // is no action its type does not show (rule 6 of `lang.md` 1.3,
            // 2.15).
            if kind == Some(Kind::Runs) && crate::action::hides_action(kernel, cx, arg)? {
                let here = place(kernel, arg);
                let data = vec![("key", Datum::Name(binder.name))];
                return Err(action_refused(kernel, here, data, KEY_HOLDS_NO_ACTION));
            }
        }
        // What a binder the type of the callee calls through is given stands
        // in that type: a call through it is a term there. So it is closed,
        // holds no action, and names nothing that may not end, which typing
        // it as in a type refuses (rule 6 of `lang.md` 1.3, 2.8).
        if !binder.key
            && cx.position() == Position::Runtime
            && kind == Some(Kind::Runs)
            && called.get(number).copied().unwrap_or(false)
            && matches!(class, Class::One | Class::Many)
            && !class::takes_or_gives_once_in(kernel, cx, &expected)?
        {
            let value = eval(kernel, cx.env(), arg)?;
            if !is_closed(kernel, cx, arg)?
                || crate::action::computes_to_action(kernel, &value)?
                || crate::action::holds_action(kernel, cx, arg)?
            {
                let here = place(kernel, arg);
                let data = vec![("binder", Datum::Name(binder.name))];
                return Err(action_refused(kernel, here, data, CALLED_IN_A_TYPE));
            }
            type_of(kernel, &cx.erased(), arg)?;
        }
        let value = value_at(kernel, &arg_cx, arg, &expected)?;
        if let Some((site, _, _)) = &mut site {
            // The goal states a fact, so each binder of its scope is only
            // mentioned there, as `goal_is_type` reads it (`lang.md` 1.2,
            // 3.1): a call through one is a term in the goal.
            let closedness = if binder.key {
                Closedness::Key
            } else {
                Closedness::Closed
            };
            let local = Local {
                ty: expected,
                definition: Some(value.clone()),
            };
            *site = site.push_as(local, closedness);
        }
        values.push(value);
    }
    if let Some((site, body, mut levels)) = site {
        levels.push((is_type(kernel, &site, body)?, place(kernel, body)));
        sort_above(kernel, &levels, at);
    }
    if let Some(id) = hole {
        let at = place(kernel, fun);
        // Every evidence is checked once, over the binders of its goal.
        // Evidence that holds only with what the site defines, a local
        // bound to the value of a statement before it, or what a branch on a
        // call refined, is read there: the checker does not yet close a hole
        // over those definitions.
        let once =
            crate::bound::as_they_are(kernel, |kernel| arith::check_once(kernel, id, at).is_ok());
        if !once {
            arith::check_evidence_at(kernel, cx, id, &values, at)?;
        }
    }
    // `held` of the prelude proves `Filled` of a value the program has in
    // hand, and `held_bounded` of `bytes.lus` that its addresses are
    // bounded, of no other value (`lang.md` 2.10).
    if let Some(Term::Global(id, ..)) = store.term(fun)
        && [
            kernel.signature.builtins().global(Known::PreludeHeld),
            kernel.signature.builtins().global(Known::BytesHeldBounded),
        ]
        .contains(&Some(id))
    {
        let in_hand = match values.as_slice() {
            [ty, value] => crate::cells::in_hand_typed(kernel, cx, value, ty)?,
            _ => false,
        };
        if !in_hand {
            return Err(kernel.refuse(at, Why::Evidence));
        }
    }
    if callee == Callee::Function {
        // A tracked function emits no code. A call in its body of a
        // function that runs is a term, as it is in a type, when the
        // function is no action: nothing of it is in the program. A call
        // of an action that runs is code, which stands nowhere there (rule
        // 6 of `lang.md` 1.3).
        let in_code = counted && !(kind == Some(Kind::Runs) && cx.in_tracked_function());
        if !in_code && !action::is_term(kernel, cx, fun, args)? {
            // A call of a definition stands at the name of what it calls.
            let (data, at) = match store.term(fun) {
                Some(Term::Global(id, ..)) => {
                    let head = place(kernel, fun);
                    let at = if head.is_checker() { at } else { head };
                    (vec![("definition", Datum::Global(id))], at)
                }
                _ => (Vec::new(), at),
            };
            let note = match cx.in_tracked_function() && cx.position() != Position::Erased {
                true => NO_CODE_HERE,
                false => CODE_ONLY,
            };
            return Err(action_refused(kernel, at, data, note));
        }
        if action::acts_through(kernel, cx, fun, &fun_ty, kind)? {
            kernel.calls_through_once.insert(kernel.global);
        }
        // The keys of a global called where it runs choose its instance,
        // and the orders of the instructions it reaches (`lang.md` 2.15,
        // 4.10).
        if counted && let Some(Term::Global(callee, ..)) = store.term(fun) {
            // A call of an extern or of a definition with sets reads what
            // an instance may erase (`lang.md` section 5).
            crate::instances::note_call(kernel, cx, callee, &values, at);
            let keys: Vec<Value> = list
                .iter()
                .zip(&values)
                .filter(|(binder, _)| binder.key)
                .map(|(_, value)| value.clone())
                .collect();
            if !keys.is_empty() {
                let at_call = crate::order::KeyCall { callee, keys, at };
                kernel
                    .key_calls
                    .entry(kernel.global)
                    .or_default()
                    .push(at_call);
            }
        }
    }
    eval::open(kernel, closure, &values, at)
}

/// What a call calls, for the positions of its arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Callee {
    /// A constructor: the call builds a value.
    Builds,
    /// A function.
    Function,
    /// A type former or a decided hole: nothing of it runs.
    Other,
}

/// The proof an equation of a machine extern gives, applied to `arguments`
/// (`lang.md` 2.15). The arguments are those of the extern that are no
/// proof: two integers, after the two keys of their type when the extern is
/// declared for the eight types. Each is checked against its binder, the
/// two integers are literals, and the kernel decides the equation at them
/// itself: the type is the one the equation gives there, read off the
/// extern's own result type, never off the goal the hole carries. Literals
/// that do not satisfy the equation, or an integer that is no literal, are
/// `Why::Evidence`.
fn equation_proof_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    hole: eval::Hole,
    args: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let args = kernel.store.terms(args);
    let Some(decl) =
        eval::hole_extern(kernel, hole, args.len()).and_then(|id| kernel.signature.global(id))
    else {
        return Err(kernel.refuse(at, Why::Arity));
    };
    let declared = eval(kernel, &Env::new(), decl.ty)?;
    let declared = whnf(kernel, &declared)?;
    let ValueKind::Pi(telescope, _, _) = declared.kind() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // The binders of the extern after these are the proofs it is owed,
    // which its equation never reads.
    let list = binders(kernel, telescope, at)?;
    if list.len() < args.len() {
        return Err(kernel.refuse(at, Why::Arity));
    }
    // A proof stands in an erased position, and so do its arguments.
    let erased = cx.erased();
    let mut values = Vec::with_capacity(args.len());
    for (binder, &arg) in list.iter().zip(args) {
        let wanted = binder_type(kernel, telescope, binder, &values)?;
        check(kernel, &erased, arg, &wanted)?;
        values.push(eval(kernel, cx.env(), arg)?);
    }
    let keys = eval::hole_operands(hole, values.len());
    let float = matches!(hole, eval::Hole::FloatYes(_) | eval::Hole::FloatNo(_));
    for (value, &arg) in values.iter().zip(args).skip(keys) {
        let literal = match float {
            true => crate::floats::float_literal(kernel, value)?.is_some(),
            false => integers::literal(kernel, value)?.is_some(),
        };
        if !literal {
            return Err(kernel.refuse_at(arg, Why::Evidence));
        }
    }
    match eval::hole_type(kernel, hole, &values)? {
        Some(ty) => Ok(ty),
        None => Err(kernel.refuse(at, Why::Evidence)),
    }
}

/// The value a binding defines its name to, for the value `term` checked
/// against `expected` already in `cx`, the context the value stands in. A
/// call that is no term gives a new value that only its type speaks of
/// (rule 6 of `lang.md` 1.3). Any other value is named as the types after
/// it name it: a literal of an array there is the list of the contents of
/// its cells, at any depth of a value written out (2.10).
///
/// # Cost
///
/// One [`action::bound_new_value`], then one [`value_at`] when the value
/// is no such call.
///
/// # Called by
///
/// [`crate::typing::let_body`], and the backend, which defines each name
/// it lowers as the kernel's typing did.
pub fn bound_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Value, Refusal> {
    let at = place(kernel, term);
    match action::bound_new_value(kernel, cx.env(), term, at)? {
        Some(value) => Ok(value),
        None => value_at(kernel, cx, term, expected),
    }
}

/// The value of `term`, checked against `expected` already in `cx`, as the
/// types after it name it: a literal of an array there is the list of the
/// contents of its cells, at any depth of a value written out (`lang.md`
/// 2.10).
fn value_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Value, Refusal> {
    let value = action::value_of(kernel, cx, term)?;
    cells::named(kernel, cx, &value, expected)
}

/// A `let`: its type is a type that fits what is written at its head, its
/// value checks against it, and the body is typed with the binder defined to
/// the value. The type of the body cannot mention the binder, since the
/// binder always stands for its value. The value stands in an erased
/// position when the binding is of class `ghost` (`lang.md` 1.2).
fn let_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: LetId,
    at: Origin,
) -> Result<Value, Refusal> {
    let (inner, body) = let_body(kernel, cx, id, at)?;
    type_of(kernel, &inner, body)
}

/// Checks the binding of a `Let`, and gives its body with the context the
/// body stands in: the name is in scope there, with its value.
fn let_body<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: LetId,
    at: Origin,
) -> Result<(Context, TermId), Refusal> {
    let Some(data) = kernel.store.let_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    is_type(kernel, &cx.erased(), data.ty)?;
    let ty = eval(kernel, cx.env(), data.ty)?;
    class::check_written(kernel, cx, data.written, &ty, place(kernel, data.ty))?;
    // A projection off a call, `{ _ = make(x); _.size }`, reads one field
    // of what the callee gives back: where its fields are known, the
    // callee's name is read for that field alone (`lang.md` 2.8).
    let projected = match lus_term::children::projected_let(kernel.store, &data) {
        Some((call, field)) => ending::projection_in(kernel, cx, call, field, at)?,
        None => false,
    };
    let value_of_cx = match projected {
        true => cx.projecting(),
        false => cx.clone(),
    };
    if data.written != Written::Ghost
        && (action::is_action_call(kernel, &value_of_cx, data.value)?
            || action::calls_tracked(kernel, &value_of_cx, data.value)?
            || action::runs_code(kernel, data.value)?)
    {
        kernel.code_bindings.insert((kernel.global, id));
    }
    let class = binding_scale(kernel, &value_of_cx, data.written, &ty, data.value)?;
    // A binding in the program holds no function type with a binder chosen
    // at compile time (`lang.md` 2.15).
    if cx.position() == Position::Runtime
        && matches!(class, Class::One | Class::Many)
        && formation::holds_choice(kernel, cx, &ty)?
    {
        let here = match place(kernel, data.ty) {
            found if found.is_checker() => at,
            found => found,
        };
        return Err(held_choice(kernel, here, Some(data.ty)));
    }
    let value_cx = cx.under(class);
    let checked_cx = match projected {
        true => value_cx.projecting(),
        false => value_cx.clone(),
    };
    check_in(kernel, &checked_cx, data.value, &ty, true)?;
    // The frame mark of a cell is taken by the end of that cell alone, in
    // the body of the binding (`lang.md` 2.10).
    if matches!(forms::form_of(kernel, data.value), Some(Form::Cell(_))) {
        forms::frame_mark_ends(kernel, data.body)?;
    }
    let value = bound_value(kernel, &value_cx, data.value, &ty)?;
    // What a call that is no term gave has the type of its binding, which
    // says which of its fields are in the program (`lang.md` 2.10).
    if let ValueKind::Var(lvl, spine) = value.kind()
        && spine.is_empty()
        && let Some(slot) = kernel.given.get_mut(lvl)
    {
        *slot = Some(ty.clone());
    }
    let local = Local {
        ty,
        definition: Some(value),
    };
    // A binding is transparent, so a name bound to a closed term is closed
    // (`lang.md` 2.7, 2.15).
    let mut inner = cx.push_as(local, Closedness::As(data.value, cx.depth()));
    match class {
        Class::Zero => inner = inner.last_held_at_zero(),
        Class::Tracked => inner = inner.last_held_tracked(),
        Class::One | Class::Many => {}
    }
    Ok((inner, data.body))
}

/// The scale the value of a binding is counted at (`lang.md` 2.7). The value
/// runs once and is counted once, and its result belongs to the binder, used
/// at the binder's class. A variable, a path, a lambda or a local function
/// as the value is no computation: it flows into the binder, and is counted
/// at the binder's class. A binding of class `ghost` does not run, so its value
/// stands in an erased position, unless the value may not end: such a
/// binding runs where it is written whatever its class (1.2, 2.8). So does
/// a binding with nothing written whose value is a call that is no term:
/// the call stands in code whatever the class of what it gives, as `pinned
/// = memory.freeze(at = table);` does (rule 6 of 1.3). Written `ghost`, the
/// binding is erased, and the call is refused there.
///
/// # Cost
///
/// One [`binding_scale_in`].
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::binding`, the scale a binding's value is counted
/// at (`lang.md` 2.7).
///
/// # Called by
///
/// [`crate::typing::let_body`].
pub fn binding_scale<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: lus_term::term::Written,
    ty: &Value,
    value: TermId,
) -> Result<Class, Refusal> {
    let tracked = cx.position() == Position::Tracked;
    binding_scale_in(kernel, cx, tracked, None, written, ty, value)
}

/// The scale of [`binding_scale`], for a binding that stands in a tracked
/// position when `tracked` says so: nothing is in the program there, so a
/// binder declared `free` is held at `ghost` (`lang.md` 2.4). `in_code` says whether
/// the value is a call that is no term, when the caller knows it.
///
/// # Cost
///
/// One [`crate::class::counting`] of the binder's type. For a binding of class
/// `ghost` it also asks [`crate::action::is_action_call`] of the value, when the caller
/// does not know, [`crate::action::calls_tracked`] and
/// [`crate::action::runs_code`], and, if all say no,
/// [`may_not_end`] of the value, which walks the whole value term. Otherwise it
/// follows the value down its projections only.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::binding`, the scale a binding's value is counted
/// at (`lang.md` 2.7).
///
/// # Called by
///
/// `crate::marks::Walk::count_term`, `crate::atomic::Walk::walk_term`,
/// [`crate::typing::binding_scale`].
pub fn binding_scale_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    tracked: bool,
    in_code: Option<bool>,
    written: lus_term::term::Written,
    ty: &Value,
    value: TermId,
) -> Result<Class, Refusal> {
    let declared = class::counting(kernel, cx, written, ty)?;
    let class = match tracked {
        true => class::held(Class::Tracked, declared),
        false => declared,
    };
    if class == Class::Zero {
        let in_code = written != Written::Ghost
            && match in_code {
                Some(known) => known,
                None => {
                    action::is_action_call(kernel, cx, value)?
                        || action::calls_tracked(kernel, cx, value)?
                        || action::runs_code(kernel, value)?
                }
            };
        return Ok(if in_code || may_not_end(kernel, value) {
            Class::One
        } else {
            Class::Zero
        });
    }
    Ok(if flows_in(kernel, value) {
        class
    } else {
        Class::One
    })
}

/// True when the value of a binding flows into the binder as it is: a
/// variable, a path of one, a lambda or a local function (`lang.md` 2.7).
fn flows_in<S: Terms>(kernel: &Kernel<'_, S>, value: TermId) -> bool {
    let store = kernel.store;
    let mut current = value;
    loop {
        match store.term(current) {
            Some(Term::Proj(base, _, _)) => current = base,
            Some(Term::Var(_)) => return true,
            Some(Term::Lam(..)) => return current == value,
            Some(Term::Fix(id)) => {
                return current == value
                    && store.fix_data(id).map(|data| data.kind) == Some(FixKind::Function);
            }
            _ => return false,
        }
    }
}

/// True when a term holds an `unbounded` loop or mentions a definition that
/// may not end (`lang.md` 2.8: a mention is enough). A term the store does
/// not hold counts as one that may not end.
///
/// # Cost
///
/// Walks the term with a stack of its own, each distinct subterm once (a set of the
/// terms seen), and stops at the first mention; so linear in the distinct subterms
/// under `term`. The set is new for each call: a caller that asks it for the value
/// of each binding of a block walks each value, and the values nest.
///
/// # Mirrors
///
/// `lus_core::check::ends::term_may_not_end`, what may not end (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::marks::Walk::count_term`, `crate::running::erased_binding`,
/// [`crate::typing::binding_scale_in`].
pub fn may_not_end<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> bool {
    let store = kernel.store;
    let info = kernel.info;
    let mut todo = vec![term];
    let mut seen: FxSet<TermId> = FxSet::default();
    let mut parts = Vec::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return true;
        };
        match node {
            Term::Global(id, ..) if crate::listed_endless(info, id) => return true,
            Term::Fix(id)
                if store.fix_data(id).map(|data| data.unfold) != Some(Unfold::Transparent) =>
            {
                return true;
            }
            _ => {}
        }
        match ending::parts_into(store, kernel.signature, node, &mut parts) {
            Some(()) => todo.extend(parts.iter().map(|part| part.term)),
            None => return true,
        }
    }
    false
}

/// True when `term`, in `cx`, is closed: it mentions no runtime variable
/// (`lang.md` 2.15). A local of class `ghost`, a key, a ghost, and the name of a
/// local function are none; a binding is closed when its value is, and a name
/// a pattern binds when its scrutinee is. The parts of a decided hole are
/// closed on their own. A term the store does not hold is not closed.
///
/// # Cost
///
/// Walks `term` as a tree with a stack of its own, so a subterm shared in two
/// places is read at each; the locals it names are read once each (a set of the
/// levels met). For each local that is neither closed nor a key it asks
/// [`crate::class::class_of`] of its type, and it follows a binding into the
/// value it names. `crate::action::is_term` calls it on the head and on each
/// key argument of a call, and typing on each key argument, next to
/// [`is_value_form`] on the same term, so a key given a large term is walked by
/// each of them.
///
/// # Mirrors
///
/// `lus_core::check::closed::closed_computations`, what mentions no runtime
/// variable (`lang.md` 2.15).
///
/// # Called by
///
/// [`crate::action::is_term`], [`crate::typing::app_type`],
/// [`crate::typing::const_at`].
pub fn is_closed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    // Each entry is a term, how many locals of `cx` it stands among, and how
    // many binders of its own are around it. The walk keeps its own list, so
    // a deep term costs no stack.
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut read: std::collections::BTreeSet<Lvl> = std::collections::BTreeSet::new();
    let mut parts = Vec::new();
    while let Some((at, depth, under)) = todo.pop() {
        let Some(node) = store.term(at) else {
            return Ok(false);
        };
        if let Term::Var(ix) = node {
            let Some(outer) = ix.0.checked_sub(under) else {
                continue;
            };
            let Some(lvl) = Lvl::of_index(depth, Ix(outer)) else {
                return Err(kernel.refuse_at(at, Why::Malformed));
            };
            if !read.insert(lvl) {
                continue;
            }
            let closedness = cx.closedness(lvl);
            if matches!(
                closedness,
                Closedness::Closed | Closedness::Key | Closedness::Called
            ) {
                continue;
            }
            // A variable held at `ghost` or `tracked` is no variable of the
            // program, whatever bound it: a parameter, a binding or a pattern
            // (`lang.md` 2.15).
            if cx.zero_at(lvl) || cx.tracked_at(lvl) {
                continue;
            }
            let Some(local) = cx.at_level(lvl) else {
                return Err(kernel.refuse_at(at, Why::Malformed));
            };
            let ty = local.ty.clone();
            if class::class_of(kernel, cx, &ty)? == class::Class4::Zero {
                continue;
            }
            match closedness {
                Closedness::As(value, below) => todo.push((value, below, 0)),
                _ => return Ok(false),
            }
            continue;
        }
        // A decided hole is closed over the locals its goal and its
        // hypotheses mention and applied to them (`lang.md` section 3), and
        // what it proves is closed on its own.
        if let Term::App(head, _) = node
            && matches!(store.term(head), Some(Term::Decided(_)))
        {
            continue;
        }
        if ending::parts_into(store, signature, node, &mut parts).is_none() {
            return Ok(false);
        }
        for part in &parts {
            if part.edge != ending::Edge::Closed {
                todo.push((part.term, depth, under.saturating_add(part.under)));
            }
        }
    }
    Ok(true)
}

/// True when a closed term mentions a key of the context, through the
/// bindings it reads. The checker could not compute it, since a key has no
/// value in the code that names it, so each instance computes it, and one it
/// cannot is refused there (`lang.md` 2.15). A closed term with no key in it
/// is computed where it is written or it is refused.
fn is_over_keys<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut read: std::collections::BTreeSet<Lvl> = std::collections::BTreeSet::new();
    let mut parts = Vec::new();
    while let Some((at, depth, under)) = todo.pop() {
        let Some(node) = store.term(at) else {
            return Ok(false);
        };
        if let Term::Var(ix) = node {
            let Some(outer) = ix.0.checked_sub(under) else {
                continue;
            };
            let Some(lvl) = Lvl::of_index(depth, Ix(outer)) else {
                return Err(kernel.refuse_at(at, Why::Malformed));
            };
            if !read.insert(lvl) {
                continue;
            }
            match cx.closedness(lvl) {
                Closedness::Key => return Ok(true),
                Closedness::As(value, below) => todo.push((value, below, 0)),
                Closedness::Closed | Closedness::ByType | Closedness::Called => {}
            }
            continue;
        }
        if let Term::App(head, _) = node
            && matches!(store.term(head), Some(Term::Decided(_)))
        {
            continue;
        }
        if ending::parts_into(store, signature, node, &mut parts).is_none() {
            return Ok(false);
        }
        for part in &parts {
            if part.edge != ending::Edge::Closed {
                todo.push((part.term, depth, under.saturating_add(part.under)));
            }
        }
    }
    Ok(false)
}

/// A `constant` (`lang.md` 2.15): the term, typed in an erased position since it
/// never runs, is closed; the value form has the type of the term and is a
/// value form; and the strict evaluator computes the value form from the
/// term. A term that is not closed, that is stuck or that computes to
/// another value is `Why::Const`, and one cut short `Why::Limit`. The type
/// is the type of the term.
///
/// A key is a closed value of its type inside the body, and what is stuck
/// only at the keys of the definition is computed in each copy. So a term
/// that is a key carries that key: this is a key given on as the key of a
/// call, and each copy has its value form there.
fn const_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: TermId,
    form: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    // The checker runs the term as the program would, so a call that is no
    // term stands in it (`lang.md` 2.15, rule 6 of 1.3).
    let ty = type_of(kernel, &cx.with_position(Position::Runtime), written)?;
    const_at(kernel, cx, written, form, ty, at)
}

/// The rest of [`const_type`], once the term has the type `ty`: the value
/// form has it too, the term is closed, and the value form is what the term
/// computes.
fn const_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: TermId,
    form: TermId,
    ty: Value,
    at: Origin,
) -> Result<Value, Refusal> {
    check_form(kernel, cx, form, &ty)?;
    if let (Some(Term::Var(term)), Some(Term::Var(carried))) =
        (kernel.store.term(written), kernel.store.term(form))
        && term == carried
    {
        let Some(lvl) = Lvl::of_index(cx.depth(), term) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        if matches!(cx.closedness(lvl), Closedness::Key) {
            return Ok(ty);
        }
    }
    if !is_closed(kernel, cx, written)? {
        return Err(kernel.refuse(at, Why::Const));
    }
    if !is_value_form(kernel, cx, form, Forms::Written)? {
        return Err(kernel.refuse(at, Why::Const));
    }
    if !strict::agrees(kernel, cx, written, form, &ty)? {
        return Err(kernel.refuse(at, Why::Const));
    }
    Ok(ty)
}

/// Checks the value form of a `constant` against the type of its term. An
/// array literal is read by its items, each at the element type of the
/// array: the length of the literal, and the lengths inside it, are those
/// of the value the term computes, and the term carries the proof that they
/// fit where only 3.1 decides it (`lang.md` 2.15, 3.4). `strict::agrees`
/// ties the form to that value.
fn check_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    form: TermId,
    ty: &Value,
) -> Result<(), Refusal> {
    let store = kernel.store;
    let mut todo = vec![(form, ty.clone())];
    while let Some((at, ty)) = todo.pop() {
        let Some(Term::List(_, items)) = store.term(at) else {
            check(kernel, cx, at, &ty)?;
            continue;
        };
        let shape = whnf(kernel, &ty)?;
        match shape.kind() {
            ValueKind::Array(elem, _) => {
                todo.extend(store.terms(items).iter().map(|&item| (item, elem.clone())));
            }
            _ => check(kernel, cx, at, &ty)?,
        }
    }
    Ok(())
}

/// What a value form may hold besides literals, strings, constructors and
/// tuples of value forms, functions and types (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Forms {
    /// The value form a `constant` carries: nothing else.
    Written,
    /// What a key is given at a call: also a key of the context, which is a
    /// value form at each instance, a name bound to such a term, and a
    /// `constant`, which carries one.
    Key,
}

/// True when `term`, in `cx`, is a value form (`lang.md` 2.15): a literal, a
/// string, a constructor or a tuple whose runtime parts are value forms, a
/// function (a lambda, a local function), a global, or a type; and what
/// `forms` adds. An erased part is not looked at: a value form drops it. A
/// term the store does not hold is none.
///
/// # Cost
///
/// Walks the term as a tree with a stack of its own, so a subterm shared in two
/// places is read at each, and goes under no binder. Each node asks
/// [`crate::statics::is_address_form`] and [`crate::floats::is_literal_term`]. A
/// constructor or a tuple reads its telescope with [`crate::eval::binders`] and
/// asks [`crate::class::class_of`] of each binder's type to find the parts that
/// run; each local named is read once.
///
/// # Mirrors
///
/// `lus_core::check::closed::closed_computations`, what is a value form
/// (`lang.md` 2.15).
///
/// # Called by
///
/// [`crate::typing::app_type`], [`crate::typing::const_at`],
/// `crate::forms::closed_value_type`, [`crate::statics::check_cell`].
pub fn is_value_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    forms: Forms,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    // Each entry is a term and how many locals of `cx` it stands among. The
    // walk goes under no binder, and keeps its own list, so a deep term costs
    // no stack.
    let mut todo: Vec<(TermId, Lvl)> = vec![(term, cx.depth())];
    let mut read: std::collections::BTreeSet<Lvl> = std::collections::BTreeSet::new();
    while let Some((at, depth)) = todo.pop() {
        let Some(node) = store.term(at) else {
            return Ok(false);
        };
        // An address inside static memory is a symbol and a constant
        // offset: `table[3].pointer`, `pair.right.pointer` (`lang.md` 2.15).
        if crate::statics::is_address_form(kernel, at)? {
            continue;
        }
        // A float literal: the float of the bits of an integer literal
        // (`lang.md` 2.11).
        if crate::floats::is_literal_term(kernel, at) {
            continue;
        }
        // A vector constant: `splat` and `insert` of integer literals, as
        // it is written (`lang.md` 2.15).
        if crate::vectors::is_value_term(kernel, at) {
            continue;
        }
        match node {
            Term::Integer(..)
            | Term::Nat(_)
            | Term::Str(_)
            | Term::Lam(..)
            | Term::Global(..)
            | Term::Ctor(..)
            | Term::TypeCon(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..) => {}
            // `.pointer` of a constant is an address the linker resolves
            // (`lang.md` 2.15).
            Term::Form(id)
                if matches!(
                    store.form(id),
                    Some(Form::ConstantRef(_) | Form::ValueRef(..))
                ) => {}
            // An array literal of value forms is the value form of an array
            // (`lang.md` 2.15).
            Term::List(_, items) => {
                todo.extend(store.terms(items).iter().map(|&item| (item, depth)));
            }
            Term::Repeat(_, item, _) => todo.push((item, depth)),
            // A local function is a code address; a loop runs.
            Term::Fix(id) => {
                let function = store.fix_data(id).is_some_and(|data| {
                    data.kind == FixKind::Function && data.unfold == Unfold::Transparent
                });
                if !function {
                    return Ok(false);
                }
            }
            Term::Const(..) if forms == Forms::Key => {}
            Term::Var(ix) if forms == Forms::Key => {
                let Some(lvl) = Lvl::of_index(depth, ix) else {
                    return Err(kernel.refuse_at(at, Why::Malformed));
                };
                if !read.insert(lvl) {
                    continue;
                }
                match cx.closedness(lvl) {
                    Closedness::Key => {}
                    Closedness::As(value, below) => todo.push((value, below)),
                    Closedness::Closed | Closedness::ByType | Closedness::Called => {
                        return Ok(false);
                    }
                }
            }
            Term::App(head, args) => {
                let args = store.terms(args);
                match store.term(head) {
                    // A type former applied is a type.
                    Some(Term::TypeCon(..)) => {}
                    // A call of a function the checker runs, at value forms,
                    // stands for the value it computes: a value that holds a
                    // lambda is written so, since the lambda is code
                    // (`lang.md` 2.15).
                    Some(Term::Global(global, ..)) if kernel.signature.runs_in_checker(global) => {
                        todo.extend(args.iter().map(|&arg| (arg, depth)));
                    }
                    Some(Term::Ctor(ctor, ..)) => {
                        let Some((params, fields)) = eval::ctor_shape(kernel, ctor) else {
                            return Err(kernel.refuse_at(at, Why::Malformed));
                        };
                        if args.len() != params + fields {
                            return Ok(false);
                        }
                        let Some(telescope) = ctor_telescope(kernel, ctor) else {
                            return Err(kernel.refuse_at(at, Why::Malformed));
                        };
                        let env = env_below(cx, depth);
                        for part in runtime_parts(kernel, cx, &env, &telescope, args, at)? {
                            todo.push((part, depth));
                        }
                    }
                    _ => return Ok(false),
                }
            }
            Term::Tuple(ty, fields) => {
                let env = env_below(cx, depth);
                let shape = whnf_term(kernel, &env, ty)?;
                let ValueKind::TupleTy(telescope, _) = shape.kind() else {
                    return Err(kernel.refuse_at(at, Why::Malformed));
                };
                let telescope = telescope.clone();
                let fields = store.terms(fields);
                for part in runtime_parts(kernel, cx, &env, &telescope, fields, at)? {
                    todo.push((part, depth));
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The telescope of a constructor's type: the parameters of its former, read
/// as erased, then its fields (`lang.md` 2.3).
///
/// # Cost
///
/// Constant time: two lookups in the signature.
///
/// # Called by
///
/// `crate::running::erased_args`, [`crate::typing::is_value_form`].
pub fn ctor_telescope<S: Terms>(kernel: &Kernel<'_, S>, ctor: CtorId) -> Option<Telescope> {
    let decl = kernel.signature.ctor(ctor)?;
    let owner = kernel.signature.type_con(decl.type_con)?;
    Some(Telescope {
        env: Env::new(),
        id: owner.own_params,
        rest: Some(decl.own_fields),
        implicit_first: true,
        made: None,
    })
}

/// The environment of the first `depth` locals of `cx`: the one a term that
/// stands among them evaluates in.
fn env_below(cx: &Context, depth: Lvl) -> Env {
    cx.env().first(depth.0)
}

/// The arguments of `arguments`, given in `env` to the binders of `telescope`,
/// whose binder runs: it is not written `ghost` and its type is not of class `ghost`
/// (`lang.md` 1.1). A list of the wrong length is `Why::Arity`.
fn runtime_parts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    env: &Env,
    telescope: &Telescope,
    args: &[TermId],
    at: TermId,
) -> Result<Vec<TermId>, Refusal> {
    let list = binders(kernel, telescope, place(kernel, at))?;
    if list.len() != args.len() {
        return Err(kernel.refuse_at(at, Why::Arity));
    }
    let mut values = Vec::with_capacity(args.len());
    let mut parts = Vec::new();
    for (binder, &arg) in list.iter().zip(args) {
        if binder.written != Written::Ghost {
            let ty = binder_type(kernel, telescope, binder, &values)?;
            if class::class_of(kernel, cx, &ty)? != class::Class4::Zero {
                parts.push(arg);
            }
        }
        values.push(eval(kernel, env, arg)?);
    }
    Ok(parts)
}

/// A tuple: its type term is a type whose normal form is a tuple type of as
/// many binders as there are fields, and each field checks against its
/// binder's type with the earlier fields in it.
fn tuple_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: TermId,
    fields: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    // A tuple where a record is held holds the names it is given, and the
    // records written in its fields are held too (`lang.md` 2.8).
    let held = cx.held;
    let cx = &cx.unheld();
    is_type(kernel, &cx.erased(), ty)?;
    let tuple_ty = whnf_term(kernel, cx.env(), ty)?;
    let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
        return Err(kernel.refuse_at(ty, Why::Mismatch));
    };
    // The tuple types that typing computes, the type of a cut and of the
    // cell of a field (`lang.md` 2.10), are types of terms and never values
    // of one: evaluation types nothing, so no type written for a tuple
    // evaluates to one. Its binders have no term to read.
    if telescope.made.is_some() {
        return Err(kernel.refuse_at(ty, Why::Malformed));
    }
    let list = binders(kernel, telescope, at)?;
    let fields = store.terms(fields);
    if list.len() != fields.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut env = telescope.env.clone();
    for (binder, &field) in list.iter().zip(fields) {
        let expected = eval(kernel, &env, binder.ty)?;
        // Each field is taken at the class it is held at where the tuple is
        // built (`lang.md` 2.4).
        let class = class::field_held(kernel, cx, cx.holding(), binder.written, &expected)?;
        let field_cx = cx.under(class);
        match store.term(field) {
            Some(Term::Global(id, written)) if held && ending::endless(kernel, id) => {
                let found = global_type(kernel, id, written, place(kernel, field))?;
                if !crate::conv::conv(kernel, field_cx.depth(), &found, &expected)? {
                    return Err(kernel.refuse_at(field, Why::Mismatch));
                }
            }
            _ if held && ending::is_record(store, field) => {
                check(kernel, &field_cx.holding_record(), field, &expected)?;
            }
            _ => check(kernel, &field_cx, field, &expected)?,
        }
        let value = value_at(kernel, &field_cx, field, &expected)?;
        env = env.push(value);
    }
    Ok(tuple_ty)
}

/// A projection: the field of a tuple or of a record, at the projections of
/// the earlier fields (`lang.md` 2.10). A field past the end, or a base that
/// has no fields, is `Why::Malformed`.
fn proj_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    base: TermId,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    // A projection off a record whose fields are known reads one field: the
    // base is no mention, and a field that may not end is refused where it
    // must end (`lang.md` 2.8).
    let base_ty = match (
        ending::projection_in(kernel, cx, base, field, at)?,
        kernel.store.term(base),
    ) {
        (true, Some(Term::Global(id, written))) => global_type(kernel, id, written, at)?,
        // A call whose callee gives back records whose fields are known:
        // the callee's name is read for that field alone (`lang.md` 2.8).
        (true, Some(Term::App(..))) => type_of(kernel, &cx.projecting(), base)?,
        _ => type_of(kernel, cx, base)?,
    };
    // A proof of an equality of tuples is projected as the tuple of
    // equalities its type stands for (`lang.md` 1.5).
    let base_ty = crate::equality::opened(kernel, cx, &base_ty)?;
    let field_ty = proj_field_type(kernel, cx, base, &base_ty, field, at)?;
    // Two proofs of a claim are one, so a field read off a proof is a claim
    // too, or two equal proofs would give two values (rule 4 of `lang.md`
    // 1.3).
    if crate::claims::is_claim(kernel, cx, &base_ty)?
        && !crate::claims::is_claim(kernel, cx, &field_ty)?
    {
        return Err(kernel.refuse(at, Why::Claim));
    }
    Ok(field_ty)
}

/// The type of the field `field` of `base`, whose type in weak head normal
/// form is `base_ty`: a field of a tuple type or of a record.
fn proj_field_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    base: TermId,
    base_ty: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    // A proof of an equality of two applications of one former reads, for
    // each constructor, the equality of the types of its fields (`lang.md`
    // 1.5).
    if let Some(ty) = crate::equality::former_field(kernel, base_ty, field)? {
        return Ok(ty);
    }
    let base_value = eval(kernel, cx.env(), base)?;
    let earlier = |kernel: &mut Kernel<'_, S>| -> Result<Vec<Value>, Refusal> {
        (0..field)
            .map(|number| eval::project(kernel, &base_value, number, at))
            .collect()
    };
    match base_ty.kind() {
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, at)?;
            let Some(binder) = list.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let earlier = earlier(kernel)?;
            binder_type(kernel, telescope, binder, &earlier)
        }
        ValueKind::TypeCon(id, args, instance) => {
            let (fields, env) = record_fields(kernel, *id, args, instance, at)?;
            let Some(binder) = fields.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let earlier = earlier(kernel)?;
            eval(kernel, &env.extend(&earlier), binder.ty)
        }
        _ => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The fields of a record type at its parameters and its instance, and the
/// environment the field types stand in: the parameters, with the levels of
/// the former read at the instance (`lang.md` 1.4). A path is for a type with exactly
/// one constructor, but a quotient, and that constructor may refine an
/// index: the type of a field names the parameters and the fields before it,
/// never an index, so the indices of the type are not read (`lang.md` 2.10).
/// Anything else is `Why::Malformed`.
fn record_fields<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    args: &[Value],
    instance: &crate::value::Instance,
    at: Origin,
) -> Result<(Vec<Binder>, Env), Refusal> {
    let base = eval::former_env(kernel, id, instance);
    let store = kernel.store;
    let signature = kernel.signature;
    let found = signature.type_con(id).and_then(|decl| {
        let [only] = decl.ctors.as_slice() else {
            return None;
        };
        let ctor = signature.ctor(*only)?;
        let params = store.telescope_len(decl.own_params) as usize;
        let indices = store.telescope_len(decl.own_indices) as usize;
        let fields = store.telescope(ctor.own_fields)?;
        // The value of a class is read by a `match` alone (`lang.md` 2.6).
        let quotient = signature.builtins().type_con(Known::PreludeQuotient) == Some(id);
        let whole = args.len() == params.saturating_add(indices);
        (whole && !quotient).then(|| (fields.to_vec(), params))
    });
    match found.and_then(|(fields, params)| Some((fields, args.get(..params)?))) {
        Some((fields, given)) => Ok((fields, base.extend(given))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// A `match`: the scrutinee is typed, and the motive is a type under one
/// binder of the scrutinee's type. The type is the motive at the scrutinee.
/// Which branches there must be and the check of each are in `matching.rs`.
/// A `match` on an address takes apart the value in the cell, which stands
/// erased, and reads the tag through the address and the access that
/// `forms::check_place` checks (`lang.md` 2.6).
fn match_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: MatchId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let scrutinee_ty = match data.place {
        Some(place) => {
            let scrutinee_ty = type_of(kernel, &cx.erased(), data.scrutinee)?;
            let scrutinee = (data.scrutinee, &scrutinee_ty);
            forms::check_place(kernel, cx, place, scrutinee, at)?;
            scrutinee_ty
        }
        None => type_of(kernel, cx, data.scrutinee)?,
    };
    // A `match` of two arms reads a tag an instance may erase (`lang.md`
    // section 5).
    let arms = kernel
        .store
        .branches(data.branches)
        .len()
        .saturating_add(usize::from(data.default.is_some()));
    crate::instances::note_match(kernel, cx, &scrutinee_ty, arms, at);
    let motive_cx = cx.erased().push(Local {
        ty: scrutinee_ty.clone(),
        definition: None,
    });
    is_type(kernel, &motive_cx, data.motive)?;
    matching::type_of_match(kernel, cx, id, &scrutinee_ty, at)
}

/// A local function or loop: its binders and result are types, and its body
/// checks against the result under the binders and the self name, which has
/// the `Pi`. The `Fix` has that `Pi`, except a loop with no binder, which is
/// its result where it is written (`lang.md` 2.14). An opaque `Fix` stands
/// only in a definition that may not end (`lang.md` 2.8).
/// The type of a literal of an integer type: `FixedInteger(sign, width)` at the
/// constructors of its sign and of its width (`lang.md` 2.11). Its bits are
/// zero above the width, since a literal fits its type (`lang.md` 2.12): one
/// with a bit above is no literal of that type.
fn integer_type<S: Terms>(
    kernel: &Kernel<'_, S>,
    ty: IntegerType,
    bits: u64,
    at: Origin,
) -> Result<Value, Refusal> {
    let width = ty.width.bits();
    if width < u64::BITS && bits >> width != 0 {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let builtins = kernel.signature.builtins();
    let sign = match ty.sign {
        Sign::Unsigned => builtins.ctor(Known::FixedIntegersSignUnsigned),
        Sign::Signed => builtins.ctor(Known::FixedIntegersSignSigned),
    };
    let width = Width::ALL
        .iter()
        .position(|width| *width == ty.width)
        .and_then(|at| builtins.ctors(Known::WIDTHS).get(at).copied().flatten());
    let (Some(integer), Some(sign), Some(width)) = (
        builtins.global(Known::FixedIntegersFixedInteger),
        sign,
        width,
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let key = |ctor| Value::new(ValueKind::ctor(ctor, Few::new()));
    let keys = vec![key(sign), key(width)];
    Ok(Value::new(ValueKind::Global(
        integer,
        few![Elim::App(keys.into())],
        None,
    )))
}

fn fix_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: FixId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    ending::loop_in(kernel, cx, data.unfold, at)?;
    if data.kind == FixKind::Function {
        let under = cx.depth().0 + kernel.store.telescope_len(data.telescope) + 1;
        objective_captures(kernel, cx, Term::Fix(id), (data.body, under), at)?;
    }
    // A local function is of the kind of the type it is checked against. A
    // loop is of the kind of the function it stands in.
    let kind = match (data.kind, cx.opens) {
        (FixKind::Function, Some(kind)) => kind,
        (FixKind::Loop, _) if cx.in_tracked_function() => Kind::Tracked,
        _ => Kind::Runs,
    };
    let function = data.kind == FixKind::Function;
    let cx = &cx.opening(None);
    if function {
        written_in_place(kernel, cx, data.telescope, kind, Some(id), at)?;
    }
    let (inner, _) = open_telescope(kernel, cx, data.telescope, kind, Binds::Function, at)?;
    let inner = match kind {
        Kind::Tracked if function => inner.tracked_function(),
        _ => inner,
    };
    is_type(kernel, &inner.erased(), data.result)?;
    // What stands in a tracked function is tracked: its own name, and the
    // name of a loop in it, are called as a tracked function is.
    let pi_class = match kind {
        Kind::Tracked => PiClass::Tracked,
        Kind::Runs | Kind::Erased => PiClass::Computed,
    };
    let pi = self_name_type(cx.env(), data.telescope, data.result, pi_class);
    let result = eval(kernel, inner.env(), data.result)?;
    // A local function captures no runtime variable (`lang.md` 2.5), so its
    // name is a code address; a loop's name stands for the loop running.
    let closedness = match data.kind {
        FixKind::Function => Closedness::Closed,
        FixKind::Loop => Closedness::ByType,
    };
    let local = Local {
        ty: pi.clone(),
        definition: None,
    };
    let mut body_cx = inner.push_as(local, closedness);
    // A loop is called where it is written and its name only in its body,
    // so the name is a known function (`lang.md` 2.14).
    if data.kind == FixKind::Loop && !action::loop_acts_at(kernel, id, cx.env())? {
        body_cx = body_cx.last_names_loop();
    }
    check(kernel, &body_cx, data.body, &result)?;
    if data.unfold == Unfold::Opaque {
        let global = kernel.global;
        let may_not_end = crate::listed_endless(kernel.info, global);
        if !may_not_end {
            return Err(kernel.refuse(at, Why::Ending(global)));
        }
    }
    let stateless = data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0;
    // A loop with no state is called where it is written, so one that is an
    // action stands where code does only (rule 6 of `lang.md` 1.3).
    if stateless && cx.position() == Position::Erased && action::loop_acts_at(kernel, id, cx.env())?
    {
        return Err(action_refused(kernel, at, Vec::new(), CODE_ONLY));
    }
    Ok(if stateless { result } else { pi })
}

/// A decided hole: its goal is a closed type, and its type is the goal. The
/// evidence is checked by `arith.rs`. The proof of an equation of a machine
/// extern stands only applied to the literals it is the proof at (`lang.md`
/// 2.15), so it is refused bare.
fn decided_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    at: Origin,
) -> Result<Value, Refusal> {
    if eval::equation_hole(kernel, id).is_some() {
        return Err(kernel.refuse(at, Why::Evidence));
    }
    crate::bound::as_they_are(kernel, |kernel| {
        let goal = decided_goal(kernel, id, at)?;
        arith::check_once(kernel, id, at)?;
        Ok(goal)
    })
}

/// The goal of a decided hole that stands applied to nothing, once it is a
/// closed type. The goal of a hole applied to the locals of its site is
/// checked there, by `app_type`.
///
/// # Cost
///
/// One lookup of the hole, one [`goal_is_type`] of its goal and one
/// [`eval()`] of it.
///
/// # Called by
///
/// [`decided_type`], `crate::typing::app_type`,
/// `crate::action::calls_tracked`.
pub(crate) fn decided_goal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: DecidedId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.decided(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    goal_is_type(kernel, data.goal)?;
    eval(kernel, &Env::new(), data.goal)
}

/// Whether the goal of a hole is a type over its own binders, found once
/// for each hole (`lang.md` 3, "Who checks it").
fn goal_typed_once<S: Terms>(kernel: &mut Kernel<'_, S>, id: DecidedId) -> bool {
    if kernel
        .goals
        .get(&id)
        .is_some_and(lus_term::read_set::replay)
    {
        return true;
    }
    let Some(goal) = kernel.store.decided(id).map(|data| data.goal) else {
        return false;
    };
    let (typed, reads) = lus_term::read_set::capture(|| goal_is_type(kernel, goal).is_ok());
    if typed {
        kernel.goals.insert(id, reads);
    }
    typed
}

/// The goal of a hole is a type: the `Pi` over the scope of the hole to what
/// the hole proves. It states a fact and nothing of it is in the program, so
/// each binder of the scope is only mentioned there, whatever its class, as
/// a binder of an erased function is (`lang.md` 1.2, 3.1). A call through
/// one, which was a term where the scope stands, is a term in the goal
/// (rule 6 of 1.3).
fn goal_is_type<S: Terms>(kernel: &mut Kernel<'_, S>, goal: TermId) -> Result<(), Refusal> {
    let cx = Context::new().erased();
    let Some(Term::Pi(telescope, body, PiClass::Computed)) = kernel.store.term(goal) else {
        return is_type(kernel, &cx, goal).map(|_| ());
    };
    let at = place(kernel, goal);
    let inner = open_scope(kernel, telescope, at)?;
    is_type(kernel, &inner.erased(), body).map(|_| ())
}

/// The scopes of goals opened in the check of one global, as a tree whose
/// root is the empty context: a node is a list of binders, each a type over
/// the ones before it, and holds the context under them. The goal of a hole
/// is a `Pi` over the locals in scope at the hole (`lang.md` 3.1), so the
/// holes of one scope share its binders, and each binder is typed once.
///
/// # Invariants
///
/// `contexts` holds the root first, the empty erased context, and one more for each
/// node of `children`, which maps a node and a binder to the node under it. The
/// tree is emptied when the global, whether evidence is typed, whether
/// certificates are read, or the sorts asked of `match`es change, since what was
/// found depended on them.
#[derive(Default)]
pub(crate) struct Scopes {
    /// What typing a binder reads besides the binder: the global being
    /// checked, whether evidence is being typed, whether certificates are
    /// read instead of run, and the `match`es checked against a sort. The
    /// tree holds what was found under these, and is emptied when one of
    /// them changes.
    under: Option<(GlobalId, bool, BTreeMap<MatchId, SortClass>)>,
    /// The node under each node and one more binder.
    children: FxMap<(usize, Binder), usize>,
    /// The context of each node, the root first.
    contexts: Vec<Context>,
}

impl Scopes {
    /// True when the tree holds what was found under the state of `kernel`.
    fn holds<S: Terms>(&self, kernel: &Kernel<'_, S>) -> bool {
        matches!(&self.under, Some((global, in_evidence, sorts))
            if *global == kernel.global
                && *in_evidence == (kernel.in_evidence > 0)
                && *sorts == kernel.sorts_asked)
    }

    /// The node at the end of the path of `binders` from the root, as far as
    /// the tree holds it, and how many of the binders the path takes.
    fn path(&self, binders: &[Binder]) -> (usize, usize) {
        let mut node = 0;
        for (taken, binder) in binders.iter().enumerate() {
            match self.children.get(&(node, *binder)) {
                Some(&child) => node = child,
                None => return (node, taken),
            }
        }
        (node, binders.len())
    }
}

/// The context of a goal under the binders of `telescope`, each checked to
/// be a type over the ones before it, as the binders of an erased function
/// are. Binders opened before under the same state are not typed again: the
/// goal is closed and the store never changes, so they give what they gave.
fn open_scope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: TelescopeId,
    at: Origin,
) -> Result<Context, Refusal> {
    let store = kernel.store;
    let Some(list) = store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if !kernel.scopes.holds(kernel) {
        let under = (
            kernel.global,
            kernel.in_evidence > 0,
            kernel.sorts_asked.clone(),
        );
        kernel.scopes = Scopes {
            under: Some(under),
            children: FxMap::default(),
            contexts: vec![Context::new().erased()],
        };
    }
    let (mut node, taken) = kernel.scopes.path(list);
    for binder in &list[taken..] {
        let Some(cx) = kernel.scopes.contexts.get(node).cloned() else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        let (_, inner) = open_binder(kernel, &cx, binder, Kind::Erased, (Binds::Function, false))?;
        let child = kernel.scopes.contexts.len();
        kernel.scopes.contexts.push(inner);
        kernel.scopes.children.insert((node, *binder), child);
        node = child;
    }
    match kernel.scopes.contexts.get(node) {
        Some(cx) => Ok(cx.clone()),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// How many binders of the goal `goal`, from the first, were found types
/// over the ones before them in the check of this global.
fn scope_opened<S: Terms>(kernel: &Kernel<'_, S>, goal: TermId) -> usize {
    let Some(Term::Pi(telescope, _, _)) = kernel.store.term(goal) else {
        return 0;
    };
    let Some(list) = kernel.store.telescope(telescope) else {
        return 0;
    };
    match kernel.scopes.holds(kernel) {
        true => kernel.scopes.path(list).1,
        false => 0,
    }
}

// ---- the signature ----------------------------------------------------------

/// Checks one global: its type is a type in the empty context, and its body,
/// when it has one, checks against its type. A definition with no body is
/// `Why::NoBody`. The body stands in an erased position when the table of
/// kinds says the global is erased, and as the body of a tracked function
/// when it says the global is tracked.
///
/// # Cost
///
/// Clears the caches before and after. One [`is_type`] of the declared type, one
/// [`crate::eval::eval`] of it, and one [`check`] of the body against it, so the
/// cost of [`check`] on the whole body, once for each global. The orders pass types
/// a global outside the run that a walk reaches, once, at the same cost.
///
/// # Called by
///
/// [`crate::check_types`], `crate::order::calls_of`,
/// [`crate::arith::readings_of`].
pub fn check_global<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    kernel.given.clear();
    kernel.typed.insert(id);
    let checked = check_global_parts(kernel, id);
    kernel.cache.clear();
    kernel.given.clear();
    checked
}

fn check_global_parts<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let cx = Context::new();
    is_type(kernel, &cx.erased(), decl.ty)?;
    let Some(body) = decl.body() else {
        return match decl.kind {
            GlobalKind::Def => Err(kernel.refuse_at(decl.ty, Why::NoBody)),
            GlobalKind::Extern => Ok(()),
        };
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let body_cx = match crate::listed_kind(kernel.info, id) {
        Some(Kind::Erased) => cx.erased(),
        Some(Kind::Tracked) => cx.tracked_function(),
        Some(Kind::Runs) | None => cx,
    };
    // The record a definition is holds the names in its fields, whatever its
    // kind (`lang.md` 2.8): a use of the definition is the mention.
    let body_cx = match ending::is_record(kernel.store, body) {
        true => body_cx.holding_record(),
        false => body_cx,
    };
    // So are the records a function gives back.
    let results: crate::fx::FxSet<TermId> = lus_term::children::result_leaves(kernel.store, body)
        .into_iter()
        .filter(|leaf| ending::is_record(kernel.store, *leaf))
        .collect();
    let body_cx = match results.is_empty() {
        true => body_cx,
        false => body_cx.giving_back(results),
    };
    check(kernel, &body_cx, body, &ty)
}

/// Checks one type former: its parameters and indices are telescopes of
/// types, its level is at least the level of every field of every
/// constructor (`lang.md` 1.4), and the class written in front of it fits
/// its fields (2.4). The parameters do not count toward the level. A tag
/// width its definition fixes holds the number of its last constructor
/// (2.2).
///
/// # Cost
///
/// Clears the caches before and after. Opens the parameters, the indices and the
/// fields of each constructor as telescopes of types, one [`is_type`] per binder,
/// and writes one level constraint per field; then one
/// [`crate::class::check_declared`]. Linear in the binders of the former and its
/// constructors, and the cost of typing each binder's type.
///
/// # Called by
///
/// [`crate::check_types`], [`crate::check_former`].
pub fn check_type_con<S: Terms>(kernel: &mut Kernel<'_, S>, id: TypeConId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_type_con_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_type_con_parts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices, level) = (decl.own_params, decl.own_indices, decl.own_level);
    let ctors = decl.ctors.clone();
    // A width `#[tagged(W)]` fixes holds the number of the last constructor
    // (`lang.md` 2.2, section 5).
    if let Some(width) = decl.tagged
        && !crate::size::tag_holds(width, ctors.len())
    {
        return Err(kernel.refuse(Origin::CHECKER, Why::Tagged));
    }
    // Which pairs of constructors may meet, which the layout reads
    // (`lang.md` 3.3).
    crate::size::check_tags(kernel, id)?;
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(
        kernel,
        &cx,
        params,
        Kind::Runs,
        Binds::Fields,
        Origin::CHECKER,
    )?;
    open_telescope(
        kernel,
        &after_params,
        indices,
        Kind::Runs,
        Binds::Fields,
        Origin::CHECKER,
    )?;
    let top = kernel.levels.of_core(level);
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.own_fields) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (_, levels) = open_telescope(
            kernel,
            &after_params,
            fields,
            Kind::Runs,
            Binds::Fields,
            Origin::CHECKER,
        )?;
        for (field, from) in levels {
            kernel.levels.at_most(field, top, kernel.global, from);
        }
    }
    class::check_declared(kernel, id)
}

/// Checks one constructor: its fields are a telescope under the parameters of
/// its type, and its result indices check against the index telescope, each
/// with the earlier ones in it.
///
/// # Cost
///
/// Clears the caches before and after. Opens the parameters and the fields as
/// telescopes of types, one [`is_type`] per binder, then for each result index
/// one [`crate::eval::binder_type`], one [`check`] and one
/// [`crate::eval::eval`]. Linear in the binders and result indices of the
/// constructor, and the cost of typing each.
///
/// # Called by
///
/// [`crate::check_types`], [`crate::check_former`].
pub fn check_ctor<S: Terms>(kernel: &mut Kernel<'_, S>, id: CtorId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_ctor_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_ctor_parts<S: Terms>(kernel: &mut Kernel<'_, S>, id: CtorId) -> Result<(), Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices) = (owner.own_params, owner.own_indices);
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(
        kernel,
        &cx,
        params,
        Kind::Runs,
        Binds::Fields,
        Origin::CHECKER,
    )?;
    let (after_fields, _) = open_telescope(
        kernel,
        &after_params,
        decl.own_fields,
        Kind::Runs,
        Binds::Fields,
        Origin::CHECKER,
    )?;
    let Some(index_binders) = store.telescope(indices) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let results = store.terms(decl.own_result_indices);
    if index_binders.len() != results.len() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let index_telescope = Telescope::of_term(after_params.env().clone(), indices);
    let mut values = Vec::with_capacity(results.len());
    for (binder, &result) in index_binders.iter().zip(results) {
        let expected = binder_type(kernel, &index_telescope, binder, &values)?;
        check(kernel, &after_fields, result, &expected)?;
        values.push(eval(kernel, after_fields.env(), result)?);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn local(n: u64) -> Local {
        Local {
            ty: Value::new(ValueKind::Integer(IntegerType::U64, n)),
            definition: None,
        }
    }

    #[test]
    fn a_position_is_erased_under_an_erased_binder_only() {
        let cx = Context::new();
        assert_eq!(cx.position(), Position::Runtime);
        assert_eq!(cx.under(Class::Zero).position(), Position::Erased);
        assert_eq!(cx.under(Class::One).position(), Position::Runtime);
        assert_eq!(cx.erased().under(Class::Many).position(), Position::Erased);
        // A local pushed keeps the position of the context.
        assert_eq!(cx.erased().push(local(0)).position(), Position::Erased);
    }
}
