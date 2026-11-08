//! The walk over the formation of a type that the judgments read off a type
//! share: `NoSize` (`lang.md` 3.3), `depth` (3.6), `Splits` (3.7),
//! `Objective` (3.8) and what a type mentions (4.8). Each reads the type the
//! same way and answers it differently, so the walk is written once and a
//! judgment is a table of [`Rules`] that states only what differs.
//!
//! The walk reads the type forced:
//!
//! - a fact of the judgment's own form in scope settles the whole type;
//! - a `match` that does not reduce is read branch by branch. Met again on
//!   all the same terms it adds nothing, and on other terms it is read
//!   again, as a `type` is;
//! - an array, `[T; n]` or `Array(T, n)`, is read at `T`, unless the
//!   judgment answers for it by its length;
//! - a tuple type is read field by field, each under the ones before it;
//! - a `type` is read constructor by constructor, the fields under the
//!   parameters it is given and under the fields before them;
//! - a function type is read at the types of its binders and its result,
//!   when the judgment reads it at all;
//! - a sort adds nothing;
//! - a declared type at its arguments, a variable and a stuck term are the
//!   leaves, which the judgment answers by name.
//!
//! **A type read twice.** A `type` read to its end at parameters that name
//! no variable the walk opened adds nothing where it is met again at the
//! same parameters (`lang.md` 3.6): the type of a task's cell names the
//! same `type`s many times, and read as a tree it grows with each level of
//! nesting.
//!
//! **A type that holds itself.** A `type` met again inside its own walk is
//! `Self` only at the same former and the same parameters, compared by
//! conversion: all of them, or those that make a size (3.3). At `Self` it
//! adds nothing. At other parameters it is another type, and it is read by
//! the rules again where the field stands. A reach that does not end stops
//! at a limit of the compiler, and the answer is then not decided
//! (`TooDeep`), never an acceptance.
//!
//! An error ends the walk, and nothing reads it after: a part that fails
//! leaves the stacks as they stood.

use crate::class::{Class4, Locals, branch_bodies, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{
    Cx, Unfolding, apply_at, close_body, eval_at, force_at, force_at_with, open_telescope,
};
use crate::level::LevelGraph;
use crate::value::{Closure, Elim, Env, Head, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, MatchId, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, Term};

/// How many applications of `type`s one walk stands inside at once. A `type`
/// that holds itself at parameters that never come back, `Self(.Successor(n))`,
/// is read without end, and the walk stops here.
pub const MAX_FORMERS: usize = 256;

/// How many applications of `type`s one walk reads in all. A `type` that
/// holds itself twice at other parameters is not deep and does not end in
/// years.
pub const MAX_FORMERS_READ: u32 = MAX_DEPTH;

/// Which parameters of a former make `Self` when they are the same.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SelfAt {
    /// All of them, the value parameters included (`lang.md` 3.6, 3.7,
    /// 3.8).
    All,
    /// Those of type `Type` or of a family type: a size cannot depend on an
    /// erased value (`lang.md` 3.3).
    Types,
}

/// One field the walk read, where it stands.
pub(crate) struct Field<'b> {
    /// The constructor it belongs to, or `None` for a field of a tuple type.
    pub(crate) ctor: Option<CtorId>,
    /// Its place among the fields, from zero.
    pub(crate) place: u32,
    /// The field as declared.
    pub(crate) binder: &'b Binder,
}

/// What one judgment says where the walk leaves it the choice.
pub(crate) trait Rules<'r>: Sized {
    /// What it says of a part.
    type Answer;

    /// Which parameters make `Self`.
    const SELF_AT: SelfAt;

    /// Whether a `match` that does not reduce is read branch by branch.
    /// When it is not, it is a leaf.
    const BRANCHES: bool = true;

    /// Whether the first `match` that does not reduce, read where no other
    /// is being read, adds nothing when its reach does not end: a family
    /// that calls itself on other terms for ever mentions none the walk
    /// meets, and the walk goes on with the rest of the type (`lang.md`
    /// 4.8).
    const ENDLESS_MATCH_ADDS_NOTHING: bool = false;

    /// The answer that adds nothing: a sort, `Self`, a type with no field.
    fn neutral() -> Self::Answer;

    /// Whether the walk reads on after this answer of a part. A judgment
    /// that is one answer for the whole stops at the first part that is
    /// not neutral.
    fn goes_on(walk: &Walk<'_, 'r, Self>, answer: &Self::Answer) -> bool;

    /// Whether a fact of the judgment's form in scope settles `ty`.
    fn fact(_walk: &mut Walk<'_, 'r, Self>, _ty: &Value<'r>, _rec: u32) -> Result<bool, CoreError> {
        Ok(false)
    }

    /// What the judgment says of `ty` by its sort alone, before the type is
    /// forced and before any fact is read: `Some` answers for it.
    fn by_sort(
        _walk: &mut Walk<'_, 'r, Self>,
        _ty: &Value<'r>,
        _rec: u32,
    ) -> Result<Option<Self::Answer>, CoreError> {
        Ok(None)
    }

    /// A declared type at its arguments, or a call of a definition that does
    /// not reduce.
    fn declared(
        walk: &mut Walk<'_, 'r, Self>,
        id: GlobalId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Self::Answer, CoreError>;

    /// An array of that length, before its element is read: `Some` answers
    /// for it.
    fn array(
        _walk: &mut Walk<'_, 'r, Self>,
        _length: &Value<'r>,
        _rec: u32,
    ) -> Result<Option<Self::Answer>, CoreError> {
        Ok(None)
    }

    /// A function type: `None` reads the types of its binders and its
    /// result.
    fn function(
        walk: &mut Walk<'_, 'r, Self>,
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<Option<Self::Answer>, CoreError>;

    /// A variable, an application of one, a projection that does not
    /// reduce, a `type` not given all its parameters, or any other form the
    /// walk does not read.
    fn leaf(
        walk: &mut Walk<'_, 'r, Self>,
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Self::Answer, CoreError>;

    /// Whether a field is read.
    fn counts(
        _walk: &Walk<'_, 'r, Self>,
        _binder: &Binder,
        _ty: &Value<'r>,
    ) -> Result<bool, CoreError> {
        Ok(true)
    }

    /// What the answer of a field says of the type that holds it.
    fn field(_walk: &Walk<'_, 'r, Self>, answer: Self::Answer, _field: Field<'_>) -> Self::Answer {
        answer
    }

    /// A `type` at its arguments, before anything of it is read: `Some`
    /// answers for it.
    fn former(
        _walk: &mut Walk<'_, 'r, Self>,
        _id: TypeConId,
        _args: &[Value<'r>],
        _rec: u32,
    ) -> Result<Option<Self::Answer>, CoreError> {
        Ok(None)
    }

    /// A `type` every field of which went on, at its parameters, at the
    /// levels of the mention (`lang.md` 1.4).
    fn formed(
        _walk: &mut Walk<'_, 'r, Self>,
        _id: (TypeConId, crate::value::Levels<'r>),
        _given: &[Value<'r>],
        _rec: u32,
    ) -> Result<Self::Answer, CoreError> {
        Ok(Self::neutral())
    }
}

/// One variable the walk opened.
struct Opened<'r> {
    /// Its type, when the walk has it.
    ty: Option<Value<'r>>,
    /// Its name, or `None` for a place the walk skipped.
    name: Option<Name>,
}

/// One `type` whose fields the walk is reading.
struct Open<'r> {
    id: TypeConId,
    /// Its parameters, as they were given.
    given: Vec<Value<'r>>,
    /// The parameters [`Walk::is_self`] compares, each forced to its head,
    /// made the first time a former of the same `type` is met inside this
    /// one and kept while it is open.
    forced: Option<Vec<Option<Value<'r>>>>,
}

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are what the walk opened.
///
/// # Invariants
///
/// The level of the next variable is `outer.depth() + inner.len()`: `inner`
/// holds one entry per variable the walk opened, outermost first, and a part
/// that opens variables truncates it back to where it began when it returns.
/// An error leaves the stacks as they stood, and the walk is not read after
/// it, but where [`Walk::branches`] takes a reach that does not end as one
/// that adds nothing: it puts the stacks back as they were before it. `formers` and `matches` never hold more than [`MAX_FORMERS`] entries,
/// and `read` never passes [`MAX_FORMERS_READ`]: one more is `TooDeep`.
///
/// # Mirrors
///
/// `lus_kernel::formation::Walk` checks this again: the walk over the formation
/// of a type that depth, Splits, Objective and NoMask share (`lang.md` 3.6).
pub(crate) struct Walk<'a, 'r, R> {
    pub(crate) cx: &'a mut Cx<'r>,
    pub(crate) levels: &'a mut LevelGraph,
    /// What the judgment holds.
    pub(crate) rules: R,
    outer: Locals<'a, 'r>,
    inner: Vec<Opened<'r>>,
    /// The name of each field the walk is inside of, the outermost first.
    path: Vec<Name>,
    /// The formers whose fields the walk is reading, each at its parameters.
    formers: Vec<Open<'r>>,
    /// The `match`es whose branches the walk is reading, each as the stuck
    /// value it is, its scrutinee and the terms its branches close over, with
    /// the level the walk stood at when it opened them.
    matches: Vec<(Value<'r>, Lvl)>,
    /// How many applications of `type`s were read so far.
    read: u32,
    /// How many parts a fact in scope answered.
    answered: u32,
    /// Whether a `match` was taken as `Self` on a piece where other terms
    /// it closes over differ too ([`Walk::on_a_piece`]).
    assumed: bool,
    /// The `type`s read to their end, each at parameters that name no
    /// variable the walk opened: met again, each adds nothing.
    read_through: Vec<(TypeConId, Vec<Value<'r>>)>,
}

impl<'a, 'r, R: Rules<'r>> Walk<'a, 'r, R> {
    /// A walk over types that stand under `outer`, with empty stacks of its own
    /// and the rules `rules`.
    ///
    /// # Cost
    ///
    /// Constant: it moves its arguments into a value with four empty vectors.
    ///
    /// # Called by
    ///
    /// [`crate::depth::reaches`], [`crate::depth::stored`],
    /// [`crate::depth::no_mask`], [`crate::objective::objective`],
    /// [`crate::check::nosize::no_size_at`].
    pub(crate) fn new(
        cx: &'a mut Cx<'r>,
        levels: &'a mut LevelGraph,
        outer: Locals<'a, 'r>,
        rules: R,
    ) -> Walk<'a, 'r, R> {
        Walk {
            cx,
            levels,
            rules,
            outer,
            inner: Vec::new(),
            path: Vec::new(),
            formers: Vec::new(),
            matches: Vec::new(),
            read: 0,
            answered: 0,
            assumed: false,
            read_through: Vec::new(),
        }
    }

    /// The type of the variable at `level`, of the scope or one the walk
    /// opened, when the walk has it.
    ///
    /// # Cost
    ///
    /// Constant: one look in the scope or in the stack of the walk, and a
    /// clone that shares the value.
    ///
    /// # Called by
    ///
    /// `crate::check::nosize::Parts::leaf`.
    pub(crate) fn type_at(&self, level: Lvl) -> Option<Value<'r>> {
        let depth = self.outer.depth();
        match level.0.checked_sub(depth) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).and_then(|opened| opened.ty),
        }
    }

    /// The level the next variable the walk opens takes.
    pub(crate) fn level(&self) -> Lvl {
        Lvl(self.outer.depth().saturating_add(count(self.inner.len())))
    }

    /// The names of the variables the walk opened, the outermost first.
    ///
    /// # Cost
    ///
    /// Linear in the variables the walk opened: it collects their names into a
    /// new vector.
    pub(crate) fn under(&self) -> Vec<Name> {
        self.inner.iter().filter_map(|opened| opened.name).collect()
    }

    /// The fields the walk is inside of, the outermost first.
    ///
    /// # Cost
    ///
    /// Linear in the depth of the fields the walk is inside of: it clones the
    /// vector of their names.
    pub(crate) fn path(&self) -> Vec<Name> {
        self.path.clone()
    }

    /// The class of a type where the walk stands that is no tuple type,
    /// function type or array, or `None` for those: the walk reads such a
    /// type part by part, each asked on its own, so its class is not asked
    /// whole, which on a tuple that doubles at each level would read the same
    /// fields again at each.
    ///
    /// # Cost
    ///
    /// One [`force_at`] of `ty`, then one [`Walk::class`] where it is asked.
    ///
    /// # Called by
    ///
    /// `crate::depth::Mentions::fact`, `crate::check::chosen::Holds::fact`.
    pub(crate) fn class_of_whole(
        &mut self,
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<Option<Class4>, CoreError> {
        let forced = force_at(self.cx, *ty, rec)?;
        if matches!(
            forced,
            Value::TupleTy(..) | Value::Pi(..) | Value::Array(..)
        ) {
            return Ok(None);
        }
        self.class(&forced).map(Some)
    }

    /// Whether a type where the walk stands is of sort
    /// [`lus_term::term::SortClass::Prop`]: what its declaration says, before
    /// the branches it unfolds to (rule 2 of
    /// `lang.md` 1.3).
    ///
    /// # Cost
    ///
    /// One [`crate::class::is_claim`] with the types of the variables the
    /// walk opened.
    ///
    /// # Called by
    ///
    /// `crate::objective::Judge::by_sort`, `crate::depth::Depth::by_sort`.
    pub(crate) fn is_proposition(&self, ty: &Value<'r>) -> Result<bool, CoreError> {
        let outer = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(outer) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).and_then(|opened| opened.ty),
        };
        crate::class::is_claim(self.cx, Locals::Lookup(self.level(), &lookup), ty)
    }

    /// The class of a type where the walk stands.
    ///
    /// # Cost
    ///
    /// One [`class_of`] of `ty`, with a closure that looks a variable up in the
    /// caller's locals or in `inner`. The cost is that of [`class_of`]; the
    /// walk adds a clone of the type of a variable per lookup.
    ///
    /// # Called by
    ///
    /// `crate::depth::Depth::function`, `crate::objective::Judge::declared`,
    /// `crate::check::nosize::is_runtime`,
    /// `crate::check::chosen::Holds::function`, [`Walk::class_of_whole`].
    pub(crate) fn class(&self, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let outer = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(outer) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).and_then(|opened| opened.ty),
        };
        class_of(self.cx, Locals::Lookup(self.level(), &lookup), ty)
    }

    /// Whether two values are the same by conversion where the walk stands,
    /// with nothing solved.
    ///
    /// # Cost
    ///
    /// One [`convert_at`] of the two values at full mode with nothing solved:
    /// the cost of conversion, in the sizes of the two values.
    ///
    /// # Called by
    ///
    /// [`Walk::is_self`], [`Walk::branches`].
    pub(crate) fn same(
        &mut self,
        one: &Value<'r>,
        other: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: self.level(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let answer = convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, rec)?;
        Ok(answer.is_equal())
    }

    /// Whether one of `facts`, each `former(X)` or a function type that ends
    /// in one, says it of `ty` where the walk stands (`lang.md` section 3).
    ///
    /// # Cost
    ///
    /// One [`crate::check::nosize::covers_with`] per fact in `facts`, until one
    /// says it. Linear in the number of facts in scope, each a conversion.
    ///
    /// # Called by
    ///
    /// `crate::depth::Mentions::fact`, `crate::objective::Judge::fact`,
    /// `crate::check::nosize::Parts::fact`.
    pub(crate) fn said(
        &mut self,
        former: Option<GlobalId>,
        facts: &[Value<'r>],
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let depth = self.level();
        for fact in facts {
            let pair = (fact, ty);
            if crate::check::nosize::covers_with(self.cx, self.levels, depth, former, pair, rec)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Opens one variable for what comes after it.
    ///
    /// # Cost
    ///
    /// Constant: it pushes one entry on `inner`.
    ///
    /// # Called by
    ///
    /// [`crate::depth::stored`].
    pub(crate) fn open(&mut self, name: Option<Name>, ty: Option<Value<'r>>) -> Value<'r> {
        let var = Value::var(self.level());
        self.inner.push(Opened { ty, name });
        var
    }

    /// Reads one part of the type.
    ///
    /// # Cost
    ///
    /// Reads the formation of `ty` once, as a tree. It forces `ty` with
    /// [`force_at`], and then recurses into each part: a `type` constructor by
    /// constructor, each field evaluated with [`eval_at`] and read in turn, a
    /// function type at each binder and its result, a stuck `match` branch by
    /// branch. A `type` met again at the same parameters ends there, and the
    /// test is [`Walk::is_self`], against each `type` of that former the walk
    /// stands inside: one [`apart`] per parameter, each forced once, and one
    /// [`Walk::same`] per parameter where none is apart. All the applications of
    /// `type`s read in one walk are at most [`MAX_FORMERS_READ`], and at most
    /// [`MAX_FORMERS`] are open at once; one more is `TooDeep`. A walk of a
    /// `type` that holds itself at other parameters therefore costs up to that
    /// limit in applications, each with its fields, and a judgment that stops
    /// at the first answer that does not go on may read far less. Nesting past
    /// [`MAX_DEPTH`] is `TooDeep`.
    ///
    /// # Invariants
    ///
    /// Pushes and pops `formers`, `matches`, `path` and `inner` in pairs: on
    /// `Ok` they stand as they did on entry.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::formation::Walk::read` checks this again: read the
    /// formation of a type once, a former met again at the same parameters adds
    /// nothing (`lang.md` 3.6).
    ///
    /// # Called by
    ///
    /// [`crate::depth::reaches`], [`crate::depth::no_mask`],
    /// [`crate::objective::objective`], [`crate::check::nosize::no_size_at`],
    /// `crate::check::chosen::holds_chosen`.
    pub(crate) fn judge(&mut self, ty: Value<'r>, rec: u32) -> Result<R::Answer, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if let Some(answer) = R::by_sort(self, &ty, next)? {
            return Ok(answer);
        }
        if R::fact(self, &ty, next)? {
            // A fact reads the terms of a part, which the induction past
            // terms that differ takes to be read by nothing.
            if self.assumed {
                return Err(CoreError::TooDeep);
            }
            self.answered = self.answered.saturating_add(1);
            return Ok(R::neutral());
        }
        let forced = force_at(self.cx, ty, rec)?;
        if R::BRANCHES
            && let Value::Rigid(_, spine) = &forced
            && let Some(Elim::Match(id, env)) = spine.last()
        {
            let (id, env) = (*id, *env);
            return self.branches(id, &env, &forced, next);
        }
        match &forced {
            Value::Sort(..) => Ok(R::neutral()),
            Value::Array(parts) => self.array(&parts.0, &parts.1, next),
            Value::TupleTy(closure, _) => self.tuple(closure, next),
            Value::TypeCon(id, args, levels) => self.former((*id, *levels), args, forced, next),
            Value::Pi(closure, _) => match R::function(self, &forced, next)? {
                Some(answer) => Ok(answer),
                None => self.function(closure, next),
            },
            Value::Rigid(Head::Global(id, ..), spine) => {
                let id = *id;
                let args: Vec<Value> = match spine.as_slice() {
                    [] => Vec::new(),
                    [Elim::App(args)] => args.to_vec(),
                    _ => return R::leaf(self, forced, next),
                };
                if self.cx.signature().builtins().global(Known::PreludeArray) == Some(id)
                    && let [elem, length] = args.as_slice()
                {
                    return self.array(elem, length, next);
                }
                R::declared(self, id, &args, forced, next)
            }
            _ => R::leaf(self, forced, next),
        }
    }

    /// `Array(T, n)` holds values of `T` and nothing else.
    fn array(
        &mut self,
        elem: &Value<'r>,
        length: &Value<'r>,
        rec: u32,
    ) -> Result<R::Answer, CoreError> {
        match R::array(self, length, rec)? {
            Some(answer) => Ok(answer),
            None => self.judge(*elem, rec),
        }
    }

    /// A `match` that does not reduce: each of its branches. Met again on
    /// all the same terms it is the type being read and adds nothing, and so
    /// does one met again on a piece of what it takes apart; on other terms
    /// it is another type, read again up to the limit, as a `type` is
    /// (`lang.md` 3.6).
    fn branches(
        &mut self,
        id: MatchId,
        env: &Env<'r>,
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<R::Answer, CoreError> {
        if !R::ENDLESS_MATCH_ADDS_NOTHING || !self.matches.is_empty() {
            return self.read_branches(id, env, whole, rec);
        }
        // The stacks as they stand, put back when the reach does not end,
        // and the reads it took given back, so the rest of the type is read
        // as if this `match` were not there.
        let kept = (
            self.inner.len(),
            self.path.len(),
            self.formers.len(),
            self.read,
        );
        match self.read_branches(id, env, whole, rec) {
            Err(CoreError::TooDeep) => {
                self.inner.truncate(kept.0);
                self.path.truncate(kept.1);
                self.formers.truncate(kept.2);
                self.matches.clear();
                self.read = kept.3.saturating_add(1);
                Ok(R::neutral())
            }
            answer => answer,
        }
    }

    /// The branches of a `match` that does not reduce, as [`Walk::branches`]
    /// reads them.
    fn read_branches(
        &mut self,
        id: MatchId,
        env: &Env<'r>,
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<R::Answer, CoreError> {
        for at in 0..self.matches.len() {
            let Some((held, opened)) = self.matches.get(at).cloned() else {
                break;
            };
            if self.same(&held, whole, rec)? || self.on_a_piece(&held, opened, whole, rec)? {
                return Ok(R::neutral());
            }
        }
        if self.matches.len() >= MAX_FORMERS || self.read >= MAX_FORMERS_READ {
            return Err(CoreError::TooDeep);
        }
        self.read = self.read.saturating_add(1);
        let bodies = branch_bodies(self.cx, self.level(), id, env, rec)?;
        self.matches.push((*whole, self.level()));
        for body in bodies {
            let base = self.inner.len();
            for name in &body.under {
                self.open(Some(*name), None);
            }
            let answer = self.judge(body.value, rec)?;
            self.inner.truncate(base);
            if !R::goes_on(self, &answer) {
                self.matches.pop();
                return Ok(answer);
            }
        }
        self.matches.pop();
        Ok(R::neutral())
    }

    /// True when `whole` is the `match` `held` again, taking apart a piece of
    /// what `held` takes apart: a variable a branch of `held` bound, at or
    /// above the level `opened` the walk stood at when it opened `held`, with
    /// the rest of the terms it closes over the same. That is a recursive
    /// definition called on a piece of its argument, as `AllFull` of the
    /// prelude calls itself on the tail of its list: what it gives there is
    /// what it gives on the whole, by induction on the value taken apart, so
    /// it adds nothing, as a `type` met again at the same parameters does
    /// (`lang.md` 3.6).
    ///
    /// Another term it closes over may differ too, where it reduces on
    /// neither side and no fact in scope has answered a part in this walk:
    /// `FilledRep` calls itself on a piece of the layout and on `value.head`.
    /// Read on terms that do not reduce, and with no fact to compare them
    /// with, the branches read the same whichever those terms are, so the
    /// induction holds for every such term. A fact that answers after that
    /// stops the walk ([`Walk::judge`]).
    ///
    /// # Cost
    ///
    /// One conversion per term the `match` closes over, and one more where
    /// the two differ.
    ///
    /// # Invariants
    ///
    /// Answers yes only where `whole` takes apart a variable bound at or above
    /// `opened`, so a `match` on a value from outside the walk is read again.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::formation::on_a_piece`, a `match` met again on a piece of
    /// what it takes apart (`lang.md` 3.6).
    ///
    /// # Called by
    ///
    /// `crate::walk::Walk::branches`.
    fn on_a_piece(
        &mut self,
        held: &Value<'r>,
        opened: Lvl,
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let stuck = |value: &Value<'r>| match value {
            Value::Rigid(Head::Var(lvl), spine) => match spine.as_slice() {
                [Elim::Match(id, env)] => Some((*lvl, *id, *env)),
                _ => None,
            },
            _ => None,
        };
        let (Some((outer, id, before)), Some((piece, again, after))) = (stuck(held), stuck(whole))
        else {
            return Ok(false);
        };
        if id != again || piece.0 < opened.0 || before.len() != after.len() {
            return Ok(false);
        }
        let outer = Value::var(outer);
        let mut relaxed = false;
        for at in 0..before.len() {
            let level = Lvl(at);
            let (Some(one), Some(other)) = (
                before.at_level(level).cloned(),
                after.at_level(level).cloned(),
            ) else {
                return Ok(false);
            };
            if self.same(&one, &other, rec)? {
                continue;
            }
            // Where the two differ, `held` has the whole and `whole` a
            // variable bound inside the walk of `held`.
            let inside = matches!(&other, Value::Rigid(Head::Var(lvl), spine) if spine.is_empty() && lvl.0 >= opened.0);
            if inside && self.same(&one, &outer, rec)? {
                continue;
            }
            // A definition by recursion on two values takes both apart, as
            // `NaturalLessOrEqual` of the prelude calls itself on the predecessors
            // of both its numbers: the other one is a variable a branch
            // inside the walk of `held` bound too, of a value that does not
            // reduce, and no fact in scope can name it. The induction on what
            // is taken apart holds for it as for the first.
            if inside && self.stuck(&one, rec)? {
                continue;
            }
            if self.answered > 0 || !self.stuck(&one, rec)? || !self.stuck(&other, rec)? {
                return Ok(false);
            }
            relaxed = true;
        }
        if relaxed {
            self.assumed = true;
        }
        Ok(true)
    }

    /// True when `value` does not reduce: a variable, or a declared value,
    /// with what waits on it.
    fn stuck(&mut self, value: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let forced = force_at_with(self.cx, *value, rec, Unfolding::All)?;
        Ok(matches!(forced, Value::Rigid(..)))
    }

    /// A tuple type: its fields.
    fn tuple(&mut self, closure: &Closure<'r>, rec: u32) -> Result<R::Answer, CoreError> {
        let binders = self.cx.store().telescope(closure.telescope);
        let binders = binders.ok_or(CoreError::BadId)?.to_vec();
        // The fields stand above everything in scope: above the variables
        // of the walk, and above the environment the tuple type was written
        // in, whichever reaches further.
        let base = self.inner.len();
        while self.level().0 < closure.env.len() {
            self.open(None, None);
        }
        let stopped = self.fields(&binders, closure.env, None, rec)?;
        self.inner.truncate(base);
        Ok(stopped.unwrap_or_else(R::neutral))
    }

    /// A `type` at its arguments: every field of every constructor, and
    /// then what the judgment says of the whole.
    fn former(
        &mut self,
        (id, levels): (TypeConId, crate::value::Levels<'r>),
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<R::Answer, CoreError> {
        if let Some(answer) = R::former(self, id, args, rec)? {
            return Ok(answer);
        }
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(decl.own_params) as usize;
        let ctors = decl.ctors.clone();
        let Some(given) = args.get(..params) else {
            return R::leaf(self, whole, rec);
        };
        let given = given.to_vec();
        // The parameters as the walk remembers a reading of them: as they
        // are where they name no variable the walk opened, and otherwise
        // with each such variable renamed by its place among them, so a
        // `type` met again at parameters that differ only in those
        // variables is the reading it was (`lang.md` 3.6).
        let key = match self.closed(&given) {
            true => Some(given.clone()),
            false => self.renamed(&given, rec)?,
        };
        if let Some(key) = &key
            && self.was_read(id, key, rec)?
        {
            return Ok(R::neutral());
        }
        let forced = match self.is_self(id, &given, rec)? {
            Again::Yes => return Ok(R::neutral()),
            Again::No(forced) => forced,
        };
        if self.formers.len() >= MAX_FORMERS || self.read >= MAX_FORMERS_READ {
            return Err(CoreError::TooDeep);
        }
        self.read = self.read.saturating_add(1);
        self.formers.push(Open {
            id,
            given: given.clone(),
            forced,
        });
        for ctor in ctors {
            // The fields at the levels of the mention (`lang.md` 1.4).
            let read = crate::eval::read_ctor(self.cx, ctor, levels)?;
            let fields = self.cx.store().telescope(read.fields);
            let fields = fields.ok_or(CoreError::BadId)?.to_vec();
            let env = read.env.extend(self.cx.region(), given.iter().cloned());
            if let Some(answer) = self.fields(&fields, env, Some(ctor), rec)? {
                self.formers.pop();
                return Ok(answer);
            }
        }
        let answer = R::formed(self, (id, levels), &given, rec)?;
        self.formers.pop();
        if let Some(key) = key
            && R::goes_on(self, &answer)
        {
            self.read_through.push((id, key));
        }
        Ok(answer)
    }

    /// Whether every one of `given` names no variable the walk opened: each
    /// quotes in the scope of the walk's caller, where such a variable has
    /// no index.
    ///
    /// # Cost
    ///
    /// One [`crate::quote::quote`] of each parameter, folded: linear in its
    /// size. The store shares the nodes, so a parameter quoted again adds
    /// none.
    fn closed(&mut self, given: &[Value<'r>]) -> bool {
        let depth = Lvl(self.outer.depth());
        given.iter().all(|value| {
            crate::quote::quote(self.cx, depth, value, crate::quote::QuoteMode::Folded).is_ok()
        })
    }

    /// `given` with each variable the walk opened that it names renamed: the
    /// outermost of them is the variable just above the walk's caller, the
    /// next the one above that, and so on.
    /// Two lists of parameters that differ only in such variables, each
    /// standing where the other's stands, are then the same values. `None`
    /// where a parameter does not quote where the walk stands.
    ///
    /// # Cost
    ///
    /// One [`crate::quote::quote`] of each parameter where the walk stands,
    /// one walk of each quoted term over [`lus_term::children::children`], and
    /// one [`eval_at`] of each in an environment of one value per variable in
    /// scope: linear in the size of the parameters and the depth.
    fn renamed(
        &mut self,
        given: &[Value<'r>],
        rec: u32,
    ) -> Result<Option<Vec<Value<'r>>>, CoreError> {
        let outer = self.outer.depth();
        let depth = self.level();
        let mut terms = Vec::with_capacity(given.len());
        let mut order: Vec<u32> = Vec::new();
        for value in given {
            let Ok(term) =
                crate::quote::quote(self.cx, depth, value, crate::quote::QuoteMode::Folded)
            else {
                return Ok(None);
            };
            opened_in(self.cx, term, 0, depth.0, outer, &mut order, rec)?;
            terms.push(term);
        }
        order.sort_unstable();
        let mut values = Vec::with_capacity(depth.0 as usize);
        for level in 0..depth.0 {
            let at = match order.iter().position(|seen| *seen == level) {
                Some(place) => Lvl(outer.saturating_add(count(place))),
                None => Lvl(level),
            };
            values.push(Value::var(at));
        }
        let env = Env::empty().extend(self.cx.region(), values);
        let mut out = Vec::with_capacity(terms.len());
        for term in terms {
            out.push(eval_at(self.cx, &env, term, rec)?);
        }
        Ok(Some(out))
    }

    /// Whether the former `id` was read to its end at the same parameters.
    ///
    /// # Cost
    ///
    /// One [`Walk::same`] per parameter of each former of `id` read to its
    /// end, until one differs.
    fn was_read(
        &mut self,
        id: TypeConId,
        given: &[Value<'r>],
        rec: u32,
    ) -> Result<bool, CoreError> {
        for at in 0..self.read_through.len() {
            let Some((held, params)) = self.read_through.get(at) else {
                break;
            };
            if *held != id || params.len() != given.len() {
                continue;
            }
            let params = params.clone();
            let mut same = true;
            for (one, other) in params.iter().zip(given) {
                if !self.same(one, other, rec)? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a former at these parameters is one the walk is reading:
    /// `Self`, compared on the parameters the judgment names. Where it is
    /// not, the parameters it forced to compare come back, for the entry the
    /// walk opens for it.
    ///
    /// # Cost
    ///
    /// Nothing where no former of `id` is open. Otherwise one forcing of each
    /// compared parameter of `given`, and of each open former of `id` the
    /// first time it is compared, and then per open former of `id` one
    /// comparison of heads per parameter and, where none is apart, one
    /// [`Walk::same`] per parameter. A walk that opens `d` formers of one
    /// `type` forces `d` times and compares heads `d * d / 2` times: a
    /// parameter is never forced again for each former it is compared with,
    /// which made a chain of calls `natural_sum(natural_sum(lo, k), j)` cost the cube of its
    /// length.
    fn is_self(
        &mut self,
        id: TypeConId,
        given: &[Value<'r>],
        rec: u32,
    ) -> Result<Again<'r>, CoreError> {
        if !self.formers.iter().any(|open| open.id == id) {
            return Ok(Again::No(None));
        }
        let compared: Vec<bool> = match R::SELF_AT {
            SelfAt::All => vec![true; given.len()],
            SelfAt::Types => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let binders = self.cx.store().telescope(decl.own_params);
                let binders = binders.ok_or(CoreError::BadId)?;
                binders
                    .iter()
                    .map(|binder| gives_a_type(self.cx, binder.ty))
                    .collect()
            }
        };
        let mine = self.forced(given, &compared, rec)?;
        for at in 0..self.formers.len() {
            let Some(open) = self.formers.get(at) else {
                break;
            };
            if open.id != id || open.given.len() != given.len() {
                continue;
            }
            let held = open.given.clone();
            let theirs = match open.forced.clone() {
                Some(forced) => forced,
                None => {
                    let forced = self.forced(&held, &compared, rec)?;
                    if let Some(open) = self.formers.get_mut(at) {
                        open.forced = Some(forced.clone());
                    }
                    forced
                }
            };
            let apart = theirs
                .iter()
                .zip(&mine)
                .any(|pair| matches!(pair, (Some(one), Some(other)) if apart(one, other)));
            if apart {
                continue;
            }
            let mut same = true;
            for (place, (one, other)) in held.iter().zip(given).enumerate() {
                if compared.get(place).copied().unwrap_or(true) && !self.same(one, other, rec)? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(Again::Yes);
            }
        }
        Ok(Again::No(Some(mine)))
    }

    /// Each parameter that `compared` names, forced to its head with every
    /// global unfolded, for [`apart`].
    ///
    /// # Cost
    ///
    /// One [`force_at_with`] per compared parameter: the cost of its first
    /// forcing, since a glued call keeps what it unfolds to.
    fn forced(
        &mut self,
        given: &[Value<'r>],
        compared: &[bool],
        rec: u32,
    ) -> Result<Vec<Option<Value<'r>>>, CoreError> {
        given
            .iter()
            .enumerate()
            .map(
                |(place, value)| match compared.get(place).copied().unwrap_or(true) {
                    true => force_at_with(self.cx, *value, rec, Unfolding::All).map(Some),
                    false => Ok(None),
                },
            )
            .collect()
    }

    /// A run of fields, each opened for the ones after it. `Some` is the
    /// answer of the first field the walk does not go on after.
    fn fields(
        &mut self,
        binders: &[Binder],
        mut env: Env<'r>,
        ctor: Option<CtorId>,
        rec: u32,
    ) -> Result<Option<R::Answer>, CoreError> {
        let base = self.inner.len();
        let mut stopped = None;
        for (place, binder) in binders.iter().enumerate() {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            if R::counts(self, binder, &ty)? {
                self.path.push(binder.name);
                let answer = self.judge(ty, rec)?;
                self.path.pop();
                let place = count(place);
                let answer = R::field(
                    self,
                    answer,
                    Field {
                        ctor,
                        place,
                        binder,
                    },
                );
                if !R::goes_on(self, &answer) {
                    stopped = Some(answer);
                    break;
                }
            }
            env = env.push(self.cx.region(), self.open(Some(binder.name), Some(ty)));
        }
        self.inner.truncate(base);
        Ok(stopped)
    }

    /// A function type the judgment reads: the types of its binders, each
    /// under the ones before it, and its result.
    fn function(&mut self, closure: &Closure<'r>, rec: u32) -> Result<R::Answer, CoreError> {
        let binders = self.cx.store().telescope(closure.telescope);
        let binders = binders.ok_or(CoreError::BadId)?.to_vec();
        let base = self.inner.len();
        let mut env = closure.env;
        let mut fresh = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let answer = self.judge(ty, rec)?;
            if !R::goes_on(self, &answer) {
                self.inner.truncate(base);
                return Ok(answer);
            }
            let var = self.open(Some(binder.name), Some(ty));
            env = env.push(self.cx.region(), var);
            fresh.push(var);
        }
        let result = close_body(self.cx, closure, &fresh, rec)?;
        let answer = self.judge(result, rec)?;
        self.inner.truncate(base);
        Ok(answer)
    }

    /// The arguments of a declared former that are types, each read, and
    /// those that are families of types, each read under its parameters.
    /// `Some` is the answer of the first the walk does not go on after.
    ///
    /// # Cost
    ///
    /// Evaluates and forces the declared type of `id`, opens its telescope
    /// against `arguments`, and for each argument whose type is a sort or a family
    /// of types calls [`Walk::judge`] once. A family is read under fresh
    /// variables: one [`close_body`] and one [`apply_at`] per binder of the
    /// family, at most [`MAX_DEPTH`] levels of function types. So it is one
    /// `judge` per argument that is a type, each the cost of reading that type.
    ///
    /// # Called by
    ///
    /// `crate::depth::Depth::declared`, `crate::depth::Mentions::declared`.
    pub(crate) fn parameters(
        &mut self,
        id: GlobalId,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<Option<R::Answer>, CoreError> {
        let declared = self.cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let ty = eval_at(self.cx, &Env::empty(), declared, rec)?;
        let Value::Pi(closure, _) = force_at(self.cx, ty, rec)? else {
            return Ok(None);
        };
        let binders = open_telescope(self.cx, &closure, args, rec)?;
        for (binder, arg) in binders.iter().zip(args) {
            let base = self.inner.len();
            let mut sort = force_at(self.cx, binder.ty, rec)?;
            let mut arg = *arg;
            for _ in 0..MAX_DEPTH {
                sort = match sort {
                    Value::Sort(..) => {
                        let answer = self.judge(arg, rec)?;
                        if !R::goes_on(self, &answer) {
                            self.inner.truncate(base);
                            return Ok(Some(answer));
                        }
                        break;
                    }
                    Value::Pi(family, _) => {
                        let names = self.cx.store().telescope(family.telescope);
                        let names: Vec<Name> = names
                            .ok_or(CoreError::BadId)?
                            .iter()
                            .map(|binder| binder.name)
                            .collect();
                        let fresh: Vec<Value> = names
                            .into_iter()
                            .map(|name| self.open(Some(name), None))
                            .collect();
                        let result = close_body(self.cx, &family, &fresh, rec)?;
                        arg = apply_at(self.cx, arg, self.cx.region().run(fresh), rec)?;
                        force_at(self.cx, result, rec)?
                    }
                    _ => break,
                };
            }
            self.inner.truncate(base);
        }
        Ok(None)
    }
}

/// The `X` of a value that is `F(X)`, for the declared former `F` of one
/// parameter: what a fact of that form in scope speaks of.
///
/// # Cost
///
/// One [`crate::eval::force_at_with`] of `value` without unfolding, and a
/// [`force_at`] of it when it is not the former already. It reads the spine:
/// constant after the forcing.
///
/// # Called by
///
/// [`crate::depth::no_mask_of`], [`crate::depth::depth_of`],
/// [`crate::objective::objective_of`], `crate::check::nosize::open_hypothesis`.
pub(crate) fn argument_of<'r>(
    cx: &Cx<'r>,
    former: Option<GlobalId>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    // A judgment that is a definition, as `NoSize` is, is read where it is
    // written, before it unfolds.
    let folded = crate::eval::force_at_with(cx, *value, rec, crate::eval::Unfolding::No)?;
    let (id, spine) = match &folded {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(crate::value::UnfoldHead::Global(id, ..), spine, _)
            if Some(*id) == former =>
        {
            (*id, *spine)
        }
        _ => match force_at(cx, folded, rec)? {
            Value::Rigid(Head::Global(id, ..), spine) => (id, spine),
            _ => return Ok(None),
        },
    };
    Ok(match spine.as_slice() {
        [Elim::App(args)] if Some(id) == former && args.len() == 1 => args.first().cloned(),
        _ => None,
    })
}

/// Whether a binder's type, as declared, is `Type` or a function type to
/// `Type`: a type or a family of types, which is what a layout may depend on.
fn gives_a_type<'r>(cx: &Cx<'r>, ty: TermId) -> bool {
    let mut at = ty;
    for _ in 0..MAX_DEPTH {
        match cx.store().term(at) {
            Some(Term::Sort(..)) => return true,
            Some(Term::Pi(_, body, _)) => at = body,
            _ => return false,
        }
    }
    false
}

/// What [`Walk::is_self`] found of a former at its parameters.
enum Again<'r> {
    /// It is `Self`.
    Yes,
    /// It is another type: the parameters forced to compare it, where a
    /// former of the same `type` was open.
    No(Option<Vec<Option<Value<'r>>>>),
}

/// Whether two values, each forced to its head, are stuck terms that
/// conversion tells apart at once: another variable at the head, or another
/// number of eliminations after the same one. Conversion of two calls first
/// compares their arguments, and each argument the same way down to where
/// the two differ, so a chain of calls such as `natural_sum(natural_sum(lo, k), j)` met again
/// one step longer costs it a time that grows with the cube of the chain.
/// The forced forms answer at once.
///
/// # Cost
///
/// Constant: a comparison of two heads and two lengths.
///
/// # Invariants
///
/// Answers yes only where [`Walk::same`] answers no: two forced stuck terms
/// are compared by their heads and then their spines, element by element,
/// and spines of two lengths are different.
fn apart<'r>(one: &Value<'r>, other: &Value<'r>) -> bool {
    match (one, other) {
        (
            Value::Rigid(Head::Var(left), left_spine),
            Value::Rigid(Head::Var(right), right_spine),
        ) => left != right || left_spine.len() != right_spine.len(),
        _ => false,
    }
}

/// The variables the walk opened that `term` names, each added to `order`
/// once. `binders` is how many
/// binders of the term stand above the node, `depth` the scope the term was
/// quoted in, and a variable at or above `outer` is one the walk opened.
///
/// # Cost
///
/// One visit of each node of the term, through
/// [`lus_term::children::children`], and a scan of `order` at each variable
/// that names one the walk opened.
fn opened_in<'r>(
    cx: &Cx<'r>,
    term: TermId,
    binders: u32,
    depth: u32,
    outer: u32,
    order: &mut Vec<u32>,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if let Term::Var(index) = node {
        if let Some(above) = index.0.checked_sub(binders)
            && let Some(level) = depth.checked_sub(above.saturating_add(1))
            && level >= outer
            && !order.contains(&level)
        {
            order.push(level);
        }
        return Ok(());
    }
    for child in lus_term::children::children(cx.store(), cx.signature(), node)?.iter() {
        opened_in(
            cx,
            child.term,
            binders.saturating_add(child.binders),
            depth,
            outer,
            order,
            rec.saturating_add(1),
        )?;
    }
    Ok(())
}
