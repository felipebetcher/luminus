//! Strict positivity of `type` definitions (`lang.md` 2.4).
//!
//! A type may mention itself in a field only in a strictly positive position:
//! as the type of the field, or as the result of a function type, never as a
//! parameter of one. The check runs on values, so a type former is unfolded
//! before it is read and `Not(Self)` is caught. The types of a cycle of forward
//! declarations are one group and are checked together.
//!
//! A definition is opened once on a path and no more. `length(items)` opens to
//! a `match` on `items` whose branch calls `length` again, so a walk that
//! opened it every time would not end. The second time the definition is read
//! as its head: what it was applied to is walked, and its body is not, since
//! the opening above walked that body and all this call changes is the
//! arguments.
//!
//! The pass also fills `positive_params`: for each type former, which of its
//! parameters it uses only positively. That table is what lets `List(Self)`
//! pass, so the caller gives the groups in definition order and every type
//! former is checked before anything that mentions it.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::check::{CheckCode, CheckError, CheckInfo, Datum};
use crate::children::children;
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{
    Cx, OpenBinder, Unfolding, close_body, eval_at, force_at, force_at_with, open_telescope,
};
use crate::ids::{
    CtorId, FixId, GlobalId, IdHash, Lvl, MatchId, Name, TelescopeId, TermId, TypeConId,
};
use crate::library::Known;
use crate::term::{Binder, Term};
use crate::value::{Closure, Elim, Env, Head, Spine, UnfoldHead, Value};

/// Checks every constructor of every type former of one group and fills
/// `positive_params` for each of them. The errors come back in the order the
/// fields are declared; a `CoreError` is a fault of the compiler.
///
/// The group is one `type` definition, or the types of one cycle of forward
/// declarations. The caller gives the groups in definition order: rule 5 reads
/// the `positive_params` of a type former that another group already checked,
/// and one that no group has checked yet is `CoreError::BadId`.
///
/// # Cost
///
/// First fills `positive_params`: for each parameter of each type former of
/// the group that is still positive, one walk of every field of every
/// constructor, repeated until a round turns no parameter off. A parameter
/// only goes from positive to not, so there are at most as many rounds as
/// parameters of the group plus one. Then one walk of every field per member,
/// for the rules themselves. Each walk is a fresh `Read` memo, so a shared
/// call or stuck `match` is read once per walk, under one stack of opened
/// definitions, but nothing is kept from one walk to the next. Every field type
/// is evaluated again for each walk, and a definition it opens is unfolded
/// with `force_at_with`.
///
/// # Invariants
///
/// Writes `positive_params` of the type formers of the group and nothing
/// else of the table. Reads that of a type former outside the group, which
/// must already be there.
///
/// # Mirrors
///
/// `lus_kernel::positivity::check_positivity` checks this again: a type occurs
/// only strictly positively in the fields of its constructors (`lang.md` 2.4).
///
/// # Called by
///
/// `lus_elab::passes::types_of`.
pub fn check(
    cx: &Cx,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<Vec<CheckError>, CoreError> {
    fill_positive_params(cx, group, info)?;
    let mut errors = Vec::new();
    for &id in group {
        let opened = RefCell::new(Vec::new());
        let read = RefCell::new(Read::default());
        let run = Run {
            cx,
            info,
            look: Looking::Types(group),
            opened: &opened,
            read: &read,
            skip_params: false,
        };
        for field in fields_of(cx, id)? {
            if let Some(reason) = run.positive(field.ty, field.at)? {
                errors.push(error_at(cx, &field.binder, reason)?);
            }
        }
    }
    Ok(errors)
}

// ---- the rules that refuse a field -----------------------------------------

/// Rule 3: the occurrence is the type of a binder of a function type.
const LEFT_OF_ARROW: &str = "to the left of an arrow";

/// Rules 2 and 5: the occurrence is an index of a type former.
const IN_AN_INDEX: &str = "in an index of `D`";

/// Rule 5: the occurrence is in a parameter that the former does not use
/// positively.
const IN_A_PARAMETER: &str = "in parameter `p` of `D`, which `D` does not use positively";

/// Rule 6: the occurrence is in an argument of a declared former whose binder
/// is not a `Type`.
const NOT_A_TYPE: &str = "in an argument of `f`, which is not a `Type`";

/// Rule 6: the occurrence is in an argument of type `Type` that a declared
/// former of the library reads as no value of the type: the `Give` of a
/// `Trade`, or the type a judgment speaks of.
const NOT_READ_POSITIVELY: &str =
    "in an argument of `f` that it does not read as a value of the type";

/// Rule 2: the occurrence is in a parameter of a type of the group. Nothing is
/// known of a type that is still being defined, so no occurrence may stand in
/// its arguments.
const IN_A_PARAMETER_OF_SELF: &str = "in a parameter of `D`, which is being defined";

/// Rule 6 for the array type: the occurrence is in the length of an array,
/// which is no type.
const NOT_AN_ELEMENT: &str = "in the length of an array, which is not a `Type`";

/// Rule 7: the occurrence stands under something the checker cannot look
/// through, a stuck `match` or a variable applied included.
const STUCK: &str = "under a term that is stuck, so the checker cannot see where it stands";

// ---- what the walk looks for ------------------------------------------------

/// What the walk looks for: the type formers of the group, or the variable of
/// one parameter when `positive_params` is being computed.
#[derive(Clone, Copy)]
enum Looking<'a> {
    /// The type formers being defined.
    Types(&'a [TypeConId]),
    /// The variable of one parameter of one type former.
    Param(Lvl),
}

impl Looking<'_> {
    /// True when this type former is one of the ones being defined.
    fn has_type(self, id: TypeConId) -> bool {
        matches!(self, Looking::Types(group) if group.contains(&id))
    }

    /// True when this variable is the parameter the walk looks for.
    fn is_param(self, level: Lvl) -> bool {
        matches!(self, Looking::Param(target) if target == level)
    }
}

/// What the walk found where it looked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hit {
    /// A type former of the group.
    Type(TypeConId),
    /// The variable of the parameter.
    Param,
}

/// The type former or the declared function that a rule names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Blamed {
    /// A type former: `D` of the rules.
    Type(TypeConId),
    /// A declared function or type former: `f` of rule 6.
    Function(GlobalId),
}

/// Why a field is not strictly positive: what occurred, the rule that refused
/// it, and what that rule names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Reason {
    hit: Hit,
    rule: &'static str,
    blamed: Option<Blamed>,
    parameter: Option<Name>,
}

impl Reason {
    /// The occurrence and the rule it broke.
    fn new(hit: Hit, rule: &'static str) -> Reason {
        Reason {
            hit,
            rule,
            blamed: None,
            parameter: None,
        }
    }

    /// The type former the rule names.
    fn by_type(mut self, id: TypeConId) -> Reason {
        self.blamed = Some(Blamed::Type(id));
        self
    }

    /// The declared function the rule names.
    fn by_function(mut self, id: GlobalId) -> Reason {
        self.blamed = Some(Blamed::Function(id));
        self
    }

    /// The parameter the rule names.
    fn at_parameter(mut self, name: Name) -> Reason {
        self.parameter = Some(name);
        self
    }
}

/// Where the walk stands: how many variables are in scope, so that a binder it
/// opens gets a variable of its own, and how deep it has recursed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct At {
    level: Lvl,
    depth: u32,
}

impl At {
    /// Where a field of a type former stands: under the parameters and the
    /// fields before it.
    fn field(level: u32) -> At {
        At {
            level: Lvl(level),
            depth: 0,
        }
    }

    /// One step deeper, or `TooDeep` when the walk has gone far enough.
    fn deeper(self) -> Result<At, CoreError> {
        if self.depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        Ok(At {
            level: self.level,
            depth: self.depth.saturating_add(1),
        })
    }

    /// Under `count` binders that were opened with fresh variables.
    fn under(self, count: u32) -> At {
        At {
            level: Lvl(self.level.0.saturating_add(count)),
            depth: self.depth,
        }
    }
}

/// What the walk reads: the terms and the top level, the table of what every
/// type former uses positively, and what it looks for.
#[derive(Clone, Copy)]
struct Run<'a> {
    cx: &'a Cx,
    info: &'a CheckInfo,
    look: Looking<'a>,
    /// The definitions the walk stands inside, so that one which opens to a
    /// call of itself is opened once and not for ever.
    opened: &'a RefCell<Vec<Opened>>,
    /// What `occurs` found in the shared parts it read.
    read: &'a RefCell<Read>,
    /// Whether the walk skips the parameters of a constructor. It does inside
    /// an argument of a declared former whose binder is not a `Type`: typing
    /// fixes them from what the walk reads where it stands (rule 6).
    skip_params: bool,
}

/// A part of a value that copies share: a glued call, by what it calls and
/// what it is given, or a stuck `match`, by its branches and its
/// environment. Two parts are the same when they are made of the same
/// pieces, which their addresses say: a call to the same definition with
/// the same arguments opens to the same body. The key holds a copy of the
/// pieces, so no other piece takes one of those addresses while it lives.
#[derive(Clone)]
enum Shared {
    Call(UnfoldHead, Spine),
    Match(MatchId, Env),
}

impl Shared {
    /// What tells this part from every other one alive.
    fn address(&self) -> Vec<usize> {
        match self {
            Shared::Call(head, spine) => {
                let mut key = match head {
                    UnfoldHead::Global(id) => vec![0, id.index() as usize],
                    UnfoldHead::Fix(id, env) => vec![1, id.index() as usize, env.address()],
                    UnfoldHead::Local(level) => vec![6, level.0 as usize],
                };
                for elim in spine {
                    key.extend(match elim {
                        Elim::App(args) => [2, Rc::as_ptr(args).addr(), 0],
                        Elim::Proj(field, _) => [3, *field as usize, 0],
                        Elim::Match(id, env) => [4, id.index() as usize, env.address()],
                        Elim::Scope(args) => [7, Rc::as_ptr(args).addr(), 0],
                    });
                }
                key
            }
            Shared::Match(id, env) => vec![5, id.index() as usize, env.address()],
        }
    }
}

impl PartialEq for Shared {
    fn eq(&self, other: &Shared) -> bool {
        self.address() == other.address()
    }
}

impl Eq for Shared {}

impl Hash for Shared {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.address().hash(state);
    }
}

/// What `occurs` found in each shared part it read, with the definitions
/// the walk stood inside then. A value is read with a fresh variable for
/// each binder it opens, never the one looked for, so what it holds depends
/// on the value, on what is looked for, which is the same for one run, and
/// on the definitions the walk stands inside, which a definition met again
/// is read as the head of. A copy of a value is read again only under other
/// definitions: a type that holds a call twice, or a function called in
/// many places, costs one reading.
#[derive(Default)]
struct Read {
    /// What was found, by the part, the number of the stack of definitions
    /// it was read inside, and whether the parameters of a constructor were
    /// skipped.
    found: HashMap<(Shared, u32, bool), Option<Hit>, IdHash>,
    /// The number of each stack of definitions the walk has stood inside,
    /// by the stack under it and the definition on top. The empty stack is
    /// `0`.
    stacks: HashMap<(u32, Opened), u32, IdHash>,
    /// The number of the stack the walk stands inside at each depth, the
    /// innermost last.
    path: Vec<u32>,
    /// What [`Run::may_hold`] said of each global it was asked about.
    holds: HashMap<GlobalId, bool, IdHash>,
    /// What [`Run::names_of`] read in the body of each global.
    names: HashMap<GlobalId, (bool, Vec<GlobalId>), IdHash>,
}

impl Read {
    /// The number of the stack the walk stands inside.
    fn stack(&self) -> u32 {
        self.path.last().copied().unwrap_or(0)
    }
}

/// A definition the walk has opened: a global with a body, or a local
/// function. The environment a local function was made in is not part of it,
/// since what the walk reads of it is the body, which is the same every time.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Opened {
    /// A global with a body.
    Global(GlobalId),
    /// A local function.
    Fix(FixId),
    /// A binding of the scope. `force` reads one through, so the walk meets
    /// none.
    Local(Lvl),
}

impl Opened {
    /// The definition a value with this head stands for.
    fn of(head: &UnfoldHead) -> Opened {
        match head {
            UnfoldHead::Global(id) => Opened::Global(*id),
            UnfoldHead::Fix(id, _) => Opened::Fix(*id),
            UnfoldHead::Local(level) => Opened::Local(*level),
        }
    }
}

impl Run<'_> {
    /// Whether a type is strictly positive in what the run looks for, and the
    /// rule that refused it when it is not (rules 1 to 7, below).
    fn positive(&self, value: Value, at: At) -> Result<Option<Reason>, CoreError> {
        let at = at.deeper()?;
        let value = self.head(value, at)?;
        // Rule 1: nothing the run looks for stands in this type.
        let Some(hit) = self.occurs(value.clone(), at)? else {
            return Ok(None);
        };
        match &value {
            // Rule 2.
            Value::TypeCon(id, args) if self.look.has_type(*id) => self.in_self(*id, args, at),
            // Rule 5.
            Value::TypeCon(id, args) => self.in_former(*id, args, at),
            // Rule 3.
            Value::Pi(closure, _) => self.in_function(closure, at),
            // Rule 4.
            Value::TupleTy(closure, _) => self.in_tuple(closure, at),
            // Rule 2 for a parameter: the variable itself, with nothing
            // applied to it, is where the parameter may stand.
            Value::Rigid(Head::Var(level), spine)
                if self.look.is_param(*level) && spine.is_empty() =>
            {
                Ok(None)
            }
            // Rule 6.
            Value::Rigid(Head::Global(id), spine) => self.in_declared(*id, spine, hit, at),
            // Rule 6 for the array type: an array holds its element
            // (`lang.md` 2.10).
            Value::Array(parts) => self.in_memory(&parts.0, std::slice::from_ref(&parts.1), at),
            // Rule 7.
            _ => Ok(Some(Reason::new(hit, STUCK))),
        }
    }

    /// Rule 2: a type former of the group. It may stand applied to its own
    /// arguments, and no member of the group may occur in them.
    fn in_self(&self, id: TypeConId, args: &[Value], at: At) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        for (place, arg) in args.iter().enumerate() {
            let Some(hit) = self.occurs(arg.clone(), at)? else {
                continue;
            };
            let reason = match params.get(place) {
                Some(binder) => Reason::new(hit, IN_A_PARAMETER_OF_SELF).at_parameter(binder.name),
                None => Reason::new(hit, IN_AN_INDEX),
            };
            return Ok(Some(reason.by_type(id)));
        }
        Ok(None)
    }

    /// Rule 5: another type former. An argument of a parameter it uses
    /// positively is itself checked; every other argument must hold no
    /// occurrence.
    fn in_former(
        &self,
        id: TypeConId,
        args: &[Value],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        let flags = flags_of(self.info, id, params.len())?;
        for (place, arg) in args.iter().enumerate() {
            match (params.get(place), flags.get(place)) {
                (Some(_), Some(true)) => {
                    if let Some(reason) = self.positive(arg.clone(), at)? {
                        return Ok(Some(reason));
                    }
                }
                (Some(binder), _) => {
                    if let Some(hit) = self.occurs(arg.clone(), at)? {
                        let reason = Reason::new(hit, IN_A_PARAMETER)
                            .by_type(id)
                            .at_parameter(binder.name);
                        return Ok(Some(reason));
                    }
                }
                // Past the parameters stand the indices.
                (None, _) => {
                    if let Some(hit) = self.occurs(arg.clone(), at)? {
                        return Ok(Some(Reason::new(hit, IN_AN_INDEX).by_type(id)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Rule 3: a function type. Nothing may occur in the type of a binder, and
    /// the result is positive.
    fn in_function(&self, closure: &Closure, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, fresh) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        for binder in &binders {
            if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                return Ok(Some(Reason::new(hit, LEFT_OF_ARROW)));
            }
        }
        let result = close_body(self.cx, closure, &fresh, at.depth)?;
        self.positive(result, inner)
    }

    /// Rule 4: a tuple type. Every field is positive.
    fn in_tuple(&self, closure: &Closure, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, _) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        for binder in &binders {
            if let Some(reason) = self.positive(binder.ty.clone(), inner)? {
                return Ok(Some(reason));
            }
        }
        Ok(None)
    }

    /// Rule 6: a global with no body, applied. It is taken to be positive in
    /// the arguments whose binder is a `Type`, which is what `Ref(Self)`
    /// needs, and nothing may occur in the others but in the parameters of a
    /// constructor: those repeat the type the value has there, which the
    /// arguments before it fix, so `Access(at, .Uninit)` over a cell of
    /// `Option(Self)` passes (`lang.md` 2.4).
    fn in_declared(
        &self,
        id: GlobalId,
        spine: &Spine,
        hit: Hit,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let refused = Ok(Some(Reason::new(hit, STUCK)));
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (ty, has_body) = (decl.ty, decl.body.is_some());
        let [Elim::App(args)] = spine.as_slice() else {
            return refused;
        };
        // A global that is stuck although it has a body is an opaque one: what
        // it stands for never opens, so nothing of it can be seen.
        if has_body {
            return refused;
        }
        let ty = eval_at(self.cx, &Env::empty(), ty, at.depth)?;
        let Value::Pi(closure, _) = force_at(self.cx, ty, at.depth)? else {
            return refused;
        };
        if self.cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return refused;
        }
        let binders = open_telescope(self.cx, &closure, args, at.depth)?;
        for (place, (binder, arg)) in binders.iter().zip(args.iter()).enumerate() {
            let is_type = matches!(
                force_at(self.cx, binder.ty.clone(), at.depth)?,
                Value::Sort(..)
            );
            if is_type && !self.reads_positively(id, place) {
                if let Some(hit) = self.occurs(arg.clone(), at)? {
                    return Ok(Some(Reason::new(hit, NOT_READ_POSITIVELY).by_function(id)));
                }
            } else if is_type {
                if let Some(reason) = self.positive(arg.clone(), at)? {
                    return Ok(Some(reason));
                }
            } else if let Some(hit) = self.skipping_params().occurs(arg.clone(), at)? {
                return Ok(Some(Reason::new(hit, NOT_A_TYPE).by_function(id)));
            }
        }
        Ok(None)
    }

    /// Whether a declared former reads its argument at `place` as values of
    /// the type, which every one does but the `Give` of a `Trade`, the left
    /// side of a wand, and the type a judgment speaks of (`lang.md` 2.4).
    fn reads_positively(&self, id: GlobalId, place: usize) -> bool {
        let builtins = self.cx.signature().builtins();
        let is = |known: Known| builtins.global(known) == Some(id);
        let first = place == 0;
        let contrary = is(Known::TradeTrade)
            || is(Known::PreludeSplits)
            || is(Known::PreludeObjective)
            || is(Known::PreludeCapturable)
            || is(Known::PreludeNoMask);
        !(first && contrary)
    }

    /// Rule 6 for `[T; n]`: the element is checked, and nothing may occur in
    /// the length.
    fn in_memory(
        &self,
        elem: &Value,
        others: &[Value],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        for other in others {
            if let Some(hit) = self.occurs(other.clone(), at)? {
                return Ok(Some(Reason::new(hit, NOT_AN_ELEMENT)));
            }
        }
        self.positive(elem.clone(), at)
    }

    /// The first thing the run looks for that occurs in a value. The check
    /// opens what it meets, so `Phantom(Self)` holds no occurrence when
    /// `Phantom` drops its argument. A definition the walk already stands inside is read
    /// as its head instead: what it was applied to counts as occurring in it,
    /// which is what ends the walk on one that calls itself.
    ///
    /// It does not look inside the body of a local function that waits for its
    /// arguments: the body needs the environment of the call that never came,
    /// and a loop is refused as a type by another check anyway.
    fn occurs(&self, value: Value, at: At) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        let value = force_at_with(self.cx, value, at.depth, Unfolding::No)?;
        match value {
            Value::TypeCon(id, args) => {
                if self.look.has_type(id) {
                    return Ok(Some(Hit::Type(id)));
                }
                self.occurs_in_all(&args, at)
            }
            Value::Ctor(id, args) => {
                let skip = if self.skip_params {
                    ctor_params(self.cx, id)?.min(args.len())
                } else {
                    0
                };
                self.occurs_in_all(args.get(skip..).unwrap_or_default(), at)
            }
            // The type a tuple was written with is not compared anywhere,
            // and every field of it is a field of the tuple.
            Value::Tuple(_, fields) => self.occurs_in_all(&fields, at),
            Value::Rigid(head, spine) => {
                if let Head::Var(level) = head
                    && self.look.is_param(level)
                {
                    return Ok(Some(Hit::Param));
                }
                // A built-in form of memory holds its parts.
                if let Head::Form(form) = &head
                    && let Some(hit) = self.occurs_in_all(&form.values(), at)?
                {
                    return Ok(Some(hit));
                }
                self.occurs_in_spine(&spine, at)
            }
            Value::Flex(_, spine) => self.occurs_in_spine(&spine, at),
            // A definition is opened, which is what `lang.md` 2.4 asks for: a
            // name that stands for a type former opens to it, and `Not(Self)`
            // is caught. One the walk already stands inside is read as its
            // head instead: the opening above walked its body, and all this
            // call changes is the arguments.
            Value::Unfold(head, spine, work) => {
                // What the call opens to is made of what its definition
                // names and of what it is given: a definition that names
                // nothing the run looks for, and is given nothing that
                // holds it, opens to nothing that holds it.
                if let UnfoldHead::Global(id) = &head
                    && !self.may_hold(*id)?
                    && self.occurs_in_spine(&spine, at)?.is_none()
                {
                    return Ok(None);
                }
                if !self.enter(Opened::of(&head)) {
                    return self.occurs_in_spine(&spine, at);
                }
                let shared = Shared::Call(head.clone(), spine.clone());
                let found = match self.read_before(&shared) {
                    Some(found) => Ok(found),
                    None => {
                        self.read_once(shared, |run| run.occurs(work.get(run.cx, at.depth)?, at))
                    }
                };
                self.leave();
                found
            }
            Value::Pi(closure, _) | Value::Lam(closure) => {
                let (binders, fresh) = self.open(&closure, at)?;
                let inner = at.under(count(binders.len()));
                for binder in &binders {
                    if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                        return Ok(Some(hit));
                    }
                }
                let body = close_body(self.cx, &closure, &fresh, at.depth)?;
                self.occurs(body, inner)
            }
            // The body of a tuple type is the tuple type itself, so its
            // binders are all there is to look at.
            Value::TupleTy(closure, _) => {
                let (binders, _) = self.open(&closure, at)?;
                let inner = at.under(count(binders.len()));
                for binder in &binders {
                    if let Some(hit) = self.occurs(binder.ty.clone(), inner)? {
                        return Ok(Some(hit));
                    }
                }
                Ok(None)
            }
            Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => Ok(None),
            Value::Array(parts) => self.occurs_in_all(&[parts.0.clone(), parts.1.clone()], at),
        }
    }

    /// The first occurrence in a list of values.
    fn occurs_in_all(&self, values: &[Value], at: At) -> Result<Option<Hit>, CoreError> {
        for value in values {
            if let Some(hit) = self.occurs(value.clone(), at)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// The first occurrence in what waits on a stuck value.
    fn occurs_in_spine(&self, spine: &Spine, at: At) -> Result<Option<Hit>, CoreError> {
        for elim in spine {
            let found = match elim {
                Elim::App(args) | Elim::Scope(args) => self.occurs_in_all(args, at)?,
                Elim::Proj(_, _) => None,
                Elim::Match(id, env) => self.occurs_in_match(*id, env, at)?,
            };
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// The first occurrence in the branches of a `match` that waits on a stuck
    /// value. A branch body stands under the fields of its constructor and
    /// then its hypotheses, so it is evaluated under a fresh variable for each
    /// of them. The motive is the type of the `match` and not part of what it
    /// stands for, so it is not read, and neither are the hypotheses' types.
    fn occurs_in_match(&self, id: MatchId, env: &Env, at: At) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        let shared = Shared::Match(id, env.clone());
        if let Some(found) = self.read_before(&shared) {
            return Ok(found);
        }
        self.read_once(shared, |run| run.occurs_in_branches(id, env, at))
    }

    /// The same, read the first time under the definitions the walk stands
    /// inside.
    fn occurs_in_branches(&self, id: MatchId, env: &Env, at: At) -> Result<Option<Hit>, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        for branch in branches {
            let bound = match branch.ctor {
                Some(ctor) => {
                    let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                    self.cx.store().telescope_len(decl.fields)
                }
                // A tuple branch binds every field of the tuple, and the names
                // its pattern wrote are what says how many there are.
                None => count(self.cx.store().names(branch.names).len()),
            };
            // The hypotheses stand after the fields (`lang.md` 2.6).
            let bound = bound.saturating_add(self.cx.store().telescope_len(branch.hypotheses));
            let mut inner = env.clone();
            for _ in 0..bound {
                inner = inner.push(Value::var(inner.level()));
            }
            let body = eval_at(self.cx, &inner, branch.body, at.depth)?;
            if let Some(hit) = self.occurs(body, at.under(bound))? {
                return Ok(Some(hit));
            }
        }
        // A catch-all stands under no binder: its name is the scrutinee.
        if let Some(body) = data.default {
            let body = eval_at(self.cx, env, body, at.depth)?;
            if let Some(hit) = self.occurs(body, at)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// The value in weak head normal form, with every definition in the way
    /// opened: `lang.md` 2.4 is answered after type formers are unfolded, so a
    /// name that stands for one opens to it and `Not(Self)` opens to an arrow.
    /// A definition that opens to a call of itself is opened once, and what
    /// comes out of that is what the rules below read.
    fn head(&self, value: Value, at: At) -> Result<Value, CoreError> {
        let mut value = value;
        let mut depth = at.depth;
        let mut opened: Vec<Opened> = Vec::new();
        loop {
            if depth >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            depth = depth.saturating_add(1);
            value = force_at_with(self.cx, value, depth, Unfolding::No)?;
            let Value::Unfold(head, _, work) = &value else {
                return Ok(value);
            };
            let what = Opened::of(head);
            if opened.contains(&what) {
                return Ok(value);
            }
            opened.push(what);
            value = work.get(self.cx, depth)?;
        }
    }

    /// Whether the body of a global, or of a global it names, through every
    /// name, may give what the run looks for. Evaluation makes a type
    /// former only where a term names it, and a body names no variable
    /// outside it, so a global for which this is false holds an occurrence
    /// only in what it is given. An unknown the elaborator left is taken to
    /// name anything.
    fn may_hold(&self, id: GlobalId) -> Result<bool, CoreError> {
        let Looking::Types(_) = self.look else {
            return Ok(false);
        };
        if let Some(&known) = self.read.borrow().holds.get(&id) {
            return Ok(known);
        }
        let mut seen: HashSet<GlobalId, IdHash> = HashSet::default();
        seen.insert(id);
        let mut todo = vec![id];
        let mut found = false;
        while let Some(at) = todo.pop() {
            let (names_one, named) = self.names_of(at)?;
            if names_one {
                found = true;
                break;
            }
            todo.extend(named.into_iter().filter(|other| seen.insert(*other)));
        }
        self.read.borrow_mut().holds.insert(id, found);
        Ok(found)
    }

    /// Whether the body of a global names a type former the run looks for,
    /// or an unknown, and the globals it names, read once for the run.
    fn names_of(&self, id: GlobalId) -> Result<(bool, Vec<GlobalId>), CoreError> {
        if let Some(known) = self.read.borrow().names.get(&id) {
            return Ok(known.clone());
        }
        let store = self.cx.store();
        let body = self.cx.signature().global(id).ok_or(CoreError::BadId)?.body;
        let mut names_one = false;
        let mut named = Vec::new();
        let mut seen: HashSet<TermId, IdHash> = HashSet::default();
        let mut todo: Vec<TermId> = body.into_iter().collect();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            let node = store.term(at).ok_or(CoreError::BadId)?;
            match node {
                Term::TypeCon(former) if self.look.has_type(former) => names_one = true,
                Term::Meta(_) => names_one = true,
                Term::Global(other) => named.push(other),
                _ => {}
            }
            if names_one {
                break;
            }
            todo.extend(
                children(store, self.cx.signature(), node)?
                    .iter()
                    .map(|child| child.term),
            );
        }
        let known = (names_one, named);
        self.read.borrow_mut().names.insert(id, known.clone());
        Ok(known)
    }

    /// What `occurs` found in a shared part when it read it before, under
    /// the definitions the walk stands inside now.
    fn read_before(&self, shared: &Shared) -> Option<Option<Hit>> {
        let read = self.read.borrow();
        read.found
            .get(&(shared.clone(), read.stack(), self.skip_params))
            .copied()
    }

    /// Reads a shared part, and keeps what it found when the reading rests
    /// on no local definition: one a branch gave is not in force for the
    /// whole run.
    fn read_once(
        &self,
        shared: Shared,
        read: impl FnOnce(&Self) -> Result<Option<Hit>, CoreError>,
    ) -> Result<Option<Hit>, CoreError> {
        let key = (shared, self.read.borrow().stack(), self.skip_params);
        let reads = self.cx.def_reads();
        let found = read(self)?;
        if self.cx.def_reads() == reads {
            self.read.borrow_mut().found.insert(key, found);
        }
        Ok(found)
    }

    /// Takes the walk inside a definition, or says that it stands inside it
    /// already and the body is not to be read again.
    fn enter(&self, what: Opened) -> bool {
        let mut opened = self.opened.borrow_mut();
        if opened.contains(&what) {
            return false;
        }
        opened.push(what);
        let mut read = self.read.borrow_mut();
        let under = read.stack();
        let next = u32::try_from(read.stacks.len().saturating_add(1)).unwrap_or(u32::MAX);
        let stack = *read.stacks.entry((under, what)).or_insert(next);
        read.path.push(stack);
        true
    }

    /// Leaves the definition the walk just read.
    fn leave(&self) {
        self.opened.borrow_mut().pop();
        self.read.borrow_mut().path.pop();
    }

    /// The same run, skipping the parameters of a constructor.
    fn skipping_params(&self) -> Run<'_> {
        Run {
            skip_params: true,
            ..*self
        }
    }

    /// The binders of a closure, with a fresh variable for each one. The
    /// variables stand above every variable in scope, so none of them is the
    /// parameter the run may be looking for.
    fn open(&self, closure: &Closure, at: At) -> Result<(Vec<OpenBinder>, Vec<Value>), CoreError> {
        let binders = self.cx.store().telescope_len(closure.telescope);
        let fresh: Vec<Value> = (0..binders)
            .map(|step| Value::var(Lvl(at.level.0.saturating_add(step))))
            .collect();
        let open = open_telescope(self.cx, closure, &fresh, at.depth)?;
        Ok((open, fresh))
    }
}

// ---- the fields of a type former --------------------------------------------

/// One field of one constructor: the binder it was declared with, its type as
/// a value under fresh variables, and where it stands.
struct Field {
    binder: Binder,
    ty: Value,
    at: At,
}

/// Every field of every constructor of a type former, in declaration order.
/// The parameters of the type and the fields before each one are fresh
/// variables, the parameter of place `i` at level `i`.
fn fields_of(cx: &Cx, id: TypeConId) -> Result<Vec<Field>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let (params, ctors) = (decl.params, decl.ctors.clone());
    let (_, env) = open_binders(cx, params, &Env::empty(), 0)?;
    let mut fields = Vec::new();
    for ctor in ctors {
        let telescope = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
        let (open, _) = open_binders(cx, telescope, &env, 0)?;
        for (place, (binder, ty)) in open.into_iter().enumerate() {
            fields.push(Field {
                binder,
                ty,
                at: At::field(env.len().saturating_add(count(place))),
            });
        }
    }
    Ok(fields)
}

/// Every binder of a telescope with its type evaluated, and the environment
/// that gives each one a fresh variable.
fn open_binders(
    cx: &Cx,
    telescope: TelescopeId,
    env: &Env,
    depth: u32,
) -> Result<(Vec<(Binder, Value)>, Env), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = env.clone();
    let mut open = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        open.push((binder, ty));
        env = env.push(Value::var(env.level()));
    }
    Ok((open, env))
}

/// How many parameters of its type a constructor is applied to before its
/// fields.
fn ctor_params(cx: &Cx, id: CtorId) -> Result<usize, CoreError> {
    let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
    Ok(params_of(cx, decl.type_con)?.len())
}

/// The parameters of a type former.
fn params_of(cx: &Cx, id: TypeConId) -> Result<Vec<Binder>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    Ok(cx
        .store()
        .telescope(decl.params)
        .ok_or(CoreError::BadId)?
        .to_vec())
}

// ---- the table of positive parameters ---------------------------------------

/// Which parameters of the type formers of a group are used only positively.
///
/// The question is the one of the rules, with the variable of the parameter in
/// place of the group. Every parameter starts positive and one is turned off
/// when a field refuses it. A type former reads its own answer, since `List(T)`
/// holds a `List(T)`, so the answers are taken again until none changes; a
/// parameter only ever goes from positive to not, so that ends.
fn fill_positive_params(
    cx: &Cx,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    for &id in group {
        let arity = params_of(cx, id)?.len();
        record(info, id, vec![true; arity])?;
    }
    loop {
        let mut changed = false;
        for &id in group {
            let arity = count(params_of(cx, id)?.len());
            for place in 0..arity {
                if !flag(info, id, place)? {
                    continue;
                }
                let opened = RefCell::new(Vec::new());
                let read = RefCell::new(Read::default());
                let run = Run {
                    cx,
                    info,
                    look: Looking::Param(Lvl(place)),
                    opened: &opened,
                    read: &read,
                    skip_params: false,
                };
                if !uses_positively(&run, id)? {
                    set_flag(info, id, place)?;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(());
        }
    }
}

/// True when every field of every constructor is positive in what the run
/// looks for.
fn uses_positively(run: &Run, id: TypeConId) -> Result<bool, CoreError> {
    for field in fields_of(run.cx, id)? {
        if run.positive(field.ty, field.at)?.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Writes what a type former uses positively into the table, growing it to the
/// id it was given.
fn record(info: &mut CheckInfo, id: TypeConId, flags: Vec<bool>) -> Result<(), CoreError> {
    let place = id.index() as usize;
    if info.positive_params.len() <= place {
        info.positive_params
            .resize(place.saturating_add(1), Vec::new());
    }
    *info
        .positive_params
        .get_mut(place)
        .ok_or(CoreError::BadId)? = flags;
    Ok(())
}

/// Whether the parameter at `place` is still taken to be positive.
fn flag(info: &CheckInfo, id: TypeConId, place: u32) -> Result<bool, CoreError> {
    info.positive_params
        .get(id.index() as usize)
        .and_then(|flags| flags.get(place as usize))
        .copied()
        .ok_or(CoreError::BadId)
}

/// Says that the parameter at `place` is not used positively.
fn set_flag(info: &mut CheckInfo, id: TypeConId, place: u32) -> Result<(), CoreError> {
    let flag = info
        .positive_params
        .get_mut(id.index() as usize)
        .and_then(|flags| flags.get_mut(place as usize))
        .ok_or(CoreError::BadId)?;
    *flag = false;
    Ok(())
}

/// What a type former uses positively. A type former that no group has checked
/// yet is a fault of the driver: the groups come in definition order.
fn flags_of(info: &CheckInfo, id: TypeConId, arity: usize) -> Result<&[bool], CoreError> {
    let flags = info
        .positive_params
        .get(id.index() as usize)
        .ok_or(CoreError::BadId)?;
    if flags.len() != arity {
        return Err(CoreError::BadId);
    }
    Ok(flags)
}

// ---- the error --------------------------------------------------------------

/// LUS5004 where the type of the field stands: the field, what occurred in it,
/// the rule that refused it, and what that rule names.
fn error_at(cx: &Cx, binder: &Binder, reason: Reason) -> Result<CheckError, CoreError> {
    let origin = cx.store().origin(binder.ty).ok_or(CoreError::BadId)?;
    let mut error = CheckError::new(origin, CheckCode::NotStrictlyPositive)
        .with("field", Datum::Name(binder.name));
    // Only the table of positive parameters looks for a variable, and it
    // reports no error, so every occurrence an error shows is a type former.
    if let Hit::Type(id) = reason.hit {
        error = error.with("occurrence", Datum::TypeCon(id));
    }
    error = error.with("rule", Datum::Text(reason.rule));
    match reason.blamed {
        Some(Blamed::Type(id)) => error = error.with("former", Datum::TypeCon(id)),
        Some(Blamed::Function(id)) => error = error.with("function", Datum::Global(id)),
        None => {}
    }
    if let Some(name) = reason.parameter {
        error = error.with("parameter", Datum::Name(name));
    }
    Ok(error)
}
