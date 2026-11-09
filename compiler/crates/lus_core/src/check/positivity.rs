//! Strict positivity of `type` definitions (`lang.md` 2.4).
//!
//! A type may mention itself in a field only in a strictly positive position:
//! as the type of the field, or as the result of a function type, never as a
//! parameter of one. The check runs on values, so a type former is unfolded
//! before it is read and `Not(Self)` is caught. The types of a cycle of forward
//! declarations are one group and are checked together.
//!
//! A stuck `match` stands for one of its branches, and the type may stand in
//! them when nothing being defined chooses the branch (rule 8): the walk then
//! reads the scrutinee, the types of what it reads, the type of the `match`
//! and the hypotheses of its branches for the group, and checks each branch.
//! For the types of what the scrutinee reads it keeps the type of every
//! variable in scope.
//!
//! A definition is opened once on a path and no more. `length(items)` opens to
//! a `match` on `items` whose branch calls `length` again, so a walk that
//! opened it every time would not end. The second time the definition is read
//! as its head: what it was applied to is walked, and its body is not, since
//! the opening above walked that body and all this call changes is the
//! arguments.
//!
//! A type met inside the body of a definition that calls itself, at a call of
//! that definition, is read by what the definition uses positively, as a call
//! of a type former is: `Tuple(m, T)` in the body of `Tuple`. Which
//! parameters a definition uses positively is found as `positive_params` is,
//! from all of them down, and kept for the check of the group.
//!
//! The pass also fills `positive_params`: for each type former, which of its
//! parameters it uses only positively. That table is what lets `List(Self)`
//! pass, so the caller gives the groups in definition order and every type
//! former is checked before anything that mentions it.

use std::cell::RefCell;
use std::hash::{Hash, Hasher};

use crate::check::{CheckCode, CheckError, Datum};
use crate::count;
use crate::eval::{
    Cx, OpenBinder, Unfolding, apply_at, close_body, eval_at, force_at, force_at_with,
    open_telescope,
};
use crate::value::{Closure, Elim, Env, Head, Spine, UnfoldHead, Value};
use lus_term::check::CheckInfo;
use lus_term::children::children;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    CtorId, FixId, GlobalId, IdMap, IdSet, Lvl, MatchId, Name, TelescopeId, TermId, TypeConId,
};
use lus_term::library::Known;
use lus_term::term::{Binder, MatchData, Term};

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
/// with `force_at_with`. A stuck `match` that holds an occurrence costs, under
/// rule 8, one walk of the type of each variable in scope, and one walk of its
/// scrutinee, its type and its hypotheses with a `Read` of their own.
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
pub fn check<'r>(
    cx: &Cx<'r>,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<Vec<CheckError>, CoreError> {
    let tables = RefCell::new(Tables::default());
    fill_positive_params(cx, group, info, &tables)?;
    let mut errors = Vec::new();
    for &id in group {
        let opened = RefCell::new(Vec::new());
        let read = RefCell::new(Read::default());
        let scope = RefCell::new(Vec::new());
        let walking = RefCell::new(Vec::new());
        let inside = RefCell::new(Vec::new());
        let run = Run {
            cx,
            info,
            look: Looking::Types(group),
            opened: &opened,
            read: &read,
            skip_params: false,
            scope: &scope,
            walking: &walking,
            strict: None,
            inside: &inside,
            tables: &tables,
        };
        for field in fields_of(cx, id)? {
            *scope.borrow_mut() = field.scope;
            if let Some(reason) = run.positive(field.ty, field.at)? {
                errors.push(error_at(cx, &field.binder, reason)?);
            }
        }
    }
    write_fix_tables(cx, info, &tables)?;
    Ok(errors)
}

/// The local functions a term holds whose result is a sort, under the
/// binders of their function types, each with how many binders it stands
/// under in the term: the values it is made with.
fn local_type_functions<'r>(cx: &Cx<'r>, term: TermId) -> Result<Vec<(FixId, u32)>, CoreError> {
    let store = cx.store();
    let mut found = Vec::new();
    let mut seen: IdSet<(TermId, u32)> = IdSet::default();
    let mut todo = vec![(term, 0u32)];
    while let Some((at, depth)) = todo.pop() {
        if !seen.insert((at, depth)) {
            continue;
        }
        let node = store.term(at).ok_or(CoreError::BadId)?;
        if let Term::Fix(fix) = node {
            let data = store.fix_data(fix).ok_or(CoreError::BadId)?;
            let mut result = data.result;
            let gives_a_type = loop {
                match store.term(result) {
                    Some(Term::Sort(..)) => break true,
                    Some(Term::Pi(_, inner, _)) => result = inner,
                    _ => break false,
                }
            };
            if gives_a_type && data.kind == lus_term::term::FixKind::Function {
                found.push((fix, depth));
            }
        }
        for child in children(store, cx.signature(), node)? {
            todo.push((child.term, depth.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

/// Writes the table of each local function the walks asked about into
/// `info`, for the kernel to check (`compiler.md` 3.4). A table found while
/// another was being found rested on what that one assumed, so it is found
/// again here, alone.
fn write_fix_tables<'r>(
    cx: &Cx<'r>,
    info: &mut CheckInfo,
    tables: &RefCell<Tables>,
) -> Result<(), CoreError> {
    let asked = tables.borrow().fixes.clone();
    for (fix, captured) in asked {
        let known = tables.borrow().done.get(&Opened::Fix(fix)).cloned();
        let table = match known {
            Some(table) => table,
            None => {
                let mut env = Env::empty();
                for level in 0..captured {
                    env = env.push(cx.region(), Value::var(Lvl(level)));
                }
                let opened = RefCell::new(Vec::new());
                let read = RefCell::new(Read::default());
                let scope = RefCell::new(Vec::new());
                let walking = RefCell::new(Vec::new());
                let inside = RefCell::new(Vec::new());
                let run = Run {
                    cx,
                    info,
                    look: Looking::Param(Lvl(0)),
                    opened: &opened,
                    read: &read,
                    skip_params: false,
                    scope: &scope,
                    walking: &walking,
                    strict: None,
                    inside: &inside,
                    tables,
                };
                run.polarity_of(Callee::Fix(fix, env))?
            }
        };
        info.of_fix_mut(fix).polarity = table;
    }
    Ok(())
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
/// through: a variable applied, an opaque definition, anything stuck but a
/// `match`.
const STUCK: &str = "under a term that is stuck, so the checker cannot see where it stands";

/// Rule 8: the occurrence stands in a branch of a stuck `match`, and what is
/// being defined may choose the branch: it occurs in the scrutinee, in the
/// type of what the scrutinee reads, or the `match` is on an address.
const IN_THE_SCRUTINEE: &str =
    "under a `match` that is stuck on what is being defined, or on the type of what it reads";

/// Rule 8: the occurrence stands in the type of a stuck `match`, or in a
/// hypothesis of one of its branches.
const IN_THE_MOTIVE: &str =
    "in the type of a `match` that is stuck, or in a hypothesis of one of its branches";

/// Rule 8: a branch of a stuck `match` reaches the same `match` again, through
/// a definition that calls itself and that the walk does not read by its
/// parameters: a local one.
const AGAIN: &str = "under a `match` that is stuck and that one of its own branches reaches again";

/// Rule 9: the occurrence is in an argument of a definition that calls
/// itself, given to a parameter its body does not use positively.
const IN_A_PARAMETER_OF_ITSELF: &str =
    "in parameter `p` of `f`, a definition that calls itself and does not use it positively";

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
    /// A global whose type or body holds what the run looks for, read where
    /// nothing being defined may stand (rule 8).
    Global(GlobalId),
    /// Something whose type the walk cannot read, where nothing being
    /// defined may stand (rule 8): a decided hole, a binding of a call that
    /// is no term, a loop that never unfolds.
    Hidden,
}

/// What the walk knows of a variable in scope, for rule 8.
#[derive(Clone)]
enum Bound<'r> {
    /// A parameter, a field or a binder the walk opened, with its type.
    Typed(Value<'r>),
    /// A field or a hypothesis of a branch of a stuck `match` whose
    /// scrutinee rule 8 accepted: its type is made of the type of the
    /// scrutinee, which holds nothing being defined.
    Clean,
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
struct Run<'a, 'r> {
    cx: &'a Cx<'r>,
    info: &'a CheckInfo,
    look: Looking<'a>,
    /// The definitions the walk stands inside, so that one which opens to a
    /// call of itself is opened once and not for ever.
    opened: &'a RefCell<Vec<Opened>>,
    /// What `occurs` found in the shared parts it read.
    read: &'a RefCell<Read<'r>>,
    /// Whether the walk skips the parameters of a constructor. It does inside
    /// an argument of a declared former whose binder is not a `Type`: typing
    /// fixes them from what the walk reads where it stands (rule 6).
    skip_params: bool,
    /// What the walk knows of each variable in scope, by level: the
    /// parameters and the fields before the field, then what the rules
    /// opened on the path to where the walk stands. A level at or above the
    /// one the walk stands at holds what a path walked before left there.
    scope: &'a RefCell<Vec<Option<Bound<'r>>>>,
    /// The stuck `match`es whose branches the walk stands in, so that one a
    /// branch reaches again is refused rather than opened for ever (rule 8).
    walking: &'a RefCell<Vec<MatchId>>,
    /// Set while rule 8 reads a scrutinee, the type of a `match` or a
    /// hypothesis: the variables whose type holds what the run looks for,
    /// with what their type holds. A constructor of a type of the group, a
    /// global whose type or body holds it, and a head whose type is not read
    /// are found too.
    strict: Option<&'a [(Lvl, Hit)]>,
    /// The definitions whose bodies the walk stands in, globals and local
    /// functions, each opened at a call it read: a call of one of them is
    /// read by rule 9.
    inside: &'a RefCell<Vec<Opened>>,
    /// What rule 9 found of each definition, kept for the check of the group.
    tables: &'a RefCell<Tables>,
}

/// What rule 9 found of the definitions that call themselves, kept for the
/// check of one group (`lang.md` 2.4).
#[derive(Default)]
struct Tables {
    /// Which parameters each definition uses positively, once found.
    done: IdMap<Opened, Vec<bool>>,
    /// The table of each definition being found, as it stands.
    assumed: IdMap<Opened, Vec<bool>>,
    /// Whether the body of each definition, read with its parameters as
    /// variables, holds a type of the group only where it may stand: `None`
    /// where it does, and the reason where it does not.
    bodies: IdMap<Opened, Option<Reason>>,
    /// Each local function whose table was asked, with how many values it
    /// was made with: its table is written for the kernel once it is found
    /// with no other being found (`compiler.md` 3.4).
    fixes: Vec<(FixId, u32)>,
    /// How many tables and bodies are being found. What is found while
    /// another is being found rests on what that one assumes, so it is
    /// kept only when none is.
    busy: u32,
}

/// A part of a value that copies share: a glued call, by what it calls and
/// what it is given, or a stuck `match`, by its branches and its
/// environment. Two parts are the same when they are made of the same
/// pieces, which their addresses say: a call to the same definition with
/// the same arguments opens to the same body. The key holds a copy of the
/// pieces, so no other piece takes one of those addresses while it lives.
#[derive(Clone)]
enum Shared<'r> {
    Call(UnfoldHead<'r>, Spine<'r>),
    Match(MatchId, Env<'r>),
}

impl<'r> Shared<'r> {
    /// What tells this part from every other one alive.
    fn address(&self) -> Vec<usize> {
        match self {
            Shared::Call(head, spine) => {
                let mut key = match head {
                    UnfoldHead::Global(id, ..) => vec![0, id.index() as usize],
                    UnfoldHead::Fix(id, env) => vec![1, id.index() as usize, env.address()],
                    UnfoldHead::Local(level) => vec![6, level.0 as usize],
                };
                for elim in spine {
                    key.extend(match elim {
                        Elim::App(args) => [2, args.address(), 0],
                        Elim::Proj(field, _) => [3, *field as usize, 0],
                        Elim::Match(id, env) => [4, id.index() as usize, env.address()],
                        Elim::Scope(args) => [7, args.address(), 0],
                    });
                }
                key
            }
            Shared::Match(id, env) => vec![5, id.index() as usize, env.address()],
        }
    }
}

impl<'r> PartialEq for Shared<'r> {
    fn eq(&self, other: &Shared<'r>) -> bool {
        self.address() == other.address()
    }
}

impl<'r> Eq for Shared<'r> {}

impl<'r> Hash for Shared<'r> {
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
struct Read<'r> {
    /// What was found, by the part, the number of the stack of definitions
    /// it was read inside, and whether the parameters of a constructor were
    /// skipped.
    found: IdMap<(Shared<'r>, u32, bool), Option<Hit>>,
    /// The number of each stack of definitions the walk has stood inside,
    /// by the stack under it and the definition on top. The empty stack is
    /// `ghost`.
    stacks: IdMap<(u32, Opened), u32>,
    /// The number of the stack the walk stands inside at each depth, the
    /// innermost last.
    path: Vec<u32>,
    /// What [`Run::may_hold`] said of each global it was asked about.
    holds: IdMap<GlobalId, bool>,
    /// What [`Run::names_of`] read in the body of each global.
    names: IdMap<GlobalId, (bool, Vec<GlobalId>)>,
}

impl<'r> Read<'r> {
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
    fn of<'r>(head: &UnfoldHead<'r>) -> Opened {
        match head {
            UnfoldHead::Global(id, ..) => Opened::Global(*id),
            UnfoldHead::Fix(id, _) => Opened::Fix(*id),
            UnfoldHead::Local(level) => Opened::Local(*level),
        }
    }
}

/// A definition that calls itself, which rule 9 reads at a call met in its
/// own body: a global, or a local function with the values it was made with
/// (`lang.md` 2.4).
#[derive(Clone, Copy)]
enum Callee<'r> {
    Global(GlobalId),
    Fix(FixId, Env<'r>),
}

impl<'r> Callee<'r> {
    /// The definition, as the walk keeps the ones it opened.
    fn opened(self) -> Opened {
        match self {
            Callee::Global(id) => Opened::Global(id),
            Callee::Fix(id, _) => Opened::Fix(id),
        }
    }

    /// How many values a local function was made with; none for a global.
    fn captured(self) -> u32 {
        match self {
            Callee::Global(_) => 0,
            Callee::Fix(_, made_in) => made_in.level().0,
        }
    }

    /// The binders it takes: those of the function type of a global, or of
    /// the telescope of a local function. `None` for a global whose type is
    /// no function type.
    fn binders(self, cx: &Cx<'r>) -> Result<Option<Vec<Binder>>, CoreError> {
        match self {
            Callee::Global(id) => Ok(function_params(cx, id)?.map(|(_, list)| list)),
            Callee::Fix(id, _) => {
                let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                Ok(Some(
                    cx.store()
                        .telescope(data.telescope)
                        .ok_or(CoreError::BadId)?
                        .to_vec(),
                ))
            }
        }
    }
}

impl<'r> Run<'_, 'r> {
    /// Whether a type is strictly positive in what the run looks for, and the
    /// rule that refused it when it is not (rules 1 to 8, below).
    fn positive(&self, value: Value<'r>, at: At) -> Result<Option<Reason>, CoreError> {
        let at = at.deeper()?;
        let (value, opened) = self.head(value, at)?;
        // Rule 9: a call of a definition the walk stands inside, a global or
        // a local function.
        if let Value::Unfold(head @ (UnfoldHead::Global(..) | UnfoldHead::Fix(..)), spine, _) =
            &value
        {
            let what = Opened::of(head);
            if opened.contains(&what) || self.inside.borrow().contains(&what) {
                let callee = match head {
                    UnfoldHead::Fix(id, made_in) => Callee::Fix(*id, *made_in),
                    UnfoldHead::Global(id, ..) => Callee::Global(*id),
                    UnfoldHead::Local(_) => return Err(CoreError::BadId),
                };
                return self.through_itself(callee, spine, at);
            }
        }
        let before = self.inside.borrow().len();
        self.inside.borrow_mut().extend(opened);
        let found = self.positive_opened(value, at);
        self.inside.borrow_mut().truncate(before);
        found
    }

    /// [`Run::positive`] of a value in weak head normal form, whose
    /// definitions in the way the walk opened.
    fn positive_opened(&self, value: Value<'r>, at: At) -> Result<Option<Reason>, CoreError> {
        // Rule 1: nothing the run looks for stands in this type.
        let Some(hit) = self.occurs(value, at)? else {
            return Ok(None);
        };
        match &value {
            // Rule 2.
            Value::TypeCon(id, args, ..) if self.look.has_type(*id) => self.in_self(*id, args, at),
            // Rule 5.
            Value::TypeCon(id, args, ..) => self.in_former(*id, args, at),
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
            // Rule 8: a `match` stuck on its scrutinee.
            Value::Rigid(head, spine)
                if matches!(spine.as_slice().last(), Some(Elim::Match(..))) =>
            {
                self.in_match(head, spine, hit, at)
            }
            // Rule 6.
            Value::Rigid(Head::Global(id, ..), spine) => self.in_declared(*id, spine, hit, at),
            // Rule 6 for the array type: an array holds its element
            // (`lang.md` 2.10).
            Value::Array(parts) => self.in_memory(&parts.0, std::slice::from_ref(&parts.1), at),
            // Rule 7.
            _ => Ok(Some(Reason::new(hit, STUCK))),
        }
    }

    /// Rule 2: a type former of the group. It may stand applied to its own
    /// arguments, and no member of the group may occur in them.
    fn in_self(
        &self,
        id: TypeConId,
        args: &[Value<'r>],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        for (place, arg) in args.iter().enumerate() {
            let Some(hit) = self.occurs(*arg, at)? else {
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
        args: &[Value<'r>],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let params = params_of(self.cx, id)?;
        let flags = flags_of(self.info, id, params.len())?;
        for (place, arg) in args.iter().enumerate() {
            match (params.get(place), flags.get(place)) {
                (Some(_), Some(true)) => {
                    if let Some(reason) = self.positive(*arg, at)? {
                        return Ok(Some(reason));
                    }
                }
                (Some(binder), _) => {
                    if let Some(hit) = self.occurs(*arg, at)? {
                        let reason = Reason::new(hit, IN_A_PARAMETER)
                            .by_type(id)
                            .at_parameter(binder.name);
                        return Ok(Some(reason));
                    }
                }
                // Past the parameters stand the indices.
                (None, _) => {
                    if let Some(hit) = self.occurs(*arg, at)? {
                        return Ok(Some(Reason::new(hit, IN_AN_INDEX).by_type(id)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Rule 3: a function type. Nothing may occur in the type of a binder, and
    /// the result is positive.
    fn in_function(&self, closure: &Closure<'r>, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, fresh) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        for binder in &binders {
            if let Some(hit) = self.occurs(binder.ty, inner)? {
                return Ok(Some(Reason::new(hit, LEFT_OF_ARROW)));
            }
        }
        self.bind_typed(at, &binders);
        let result = close_body(self.cx, closure, &fresh, at.depth)?;
        self.positive(result, inner)
    }

    /// Rule 4: a tuple type. Every field is positive.
    fn in_tuple(&self, closure: &Closure<'r>, at: At) -> Result<Option<Reason>, CoreError> {
        let (binders, _) = self.open(closure, at)?;
        let inner = at.under(count(binders.len()));
        self.bind_typed(at, &binders);
        for binder in &binders {
            if let Some(reason) = self.positive(binder.ty, inner)? {
                return Ok(Some(reason));
            }
        }
        Ok(None)
    }

    /// Rule 8: a `match` stuck on its scrutinee stands for one of its
    /// branches, and what is being defined may stand in them when nothing
    /// being defined chooses the branch: the scrutinee holds none of it, nor
    /// does the type of what it reads, nor the type of the `match` or the
    /// hypotheses of its branches. Then each branch is positive by the same
    /// rules (`lang.md` 2.4).
    fn in_match(
        &self,
        head: &Head<'r>,
        spine: &Spine<'r>,
        hit: Hit,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let Some((Elim::Match(id, env), before)) = spine.as_slice().split_last() else {
            return Err(CoreError::BadId);
        };
        let data = self.cx.store().match_data(*id).ok_or(CoreError::BadId)?;
        // A `match` on an address reads its tag from memory, which no type
        // of the scrutinee says.
        if data.place.is_some() {
            return Ok(Some(Reason::new(hit, IN_THE_SCRUTINEE)));
        }
        if let Some(former) = data.type_con
            && self.look.has_type(former)
        {
            return Ok(Some(Reason::new(Hit::Type(former), IN_THE_SCRUTINEE)));
        }
        let tainted = self.tainted(at)?;
        let opened = RefCell::new(Vec::new());
        let read = RefCell::new(Read::default());
        let strict = Run {
            opened: &opened,
            read: &read,
            skip_params: false,
            strict: Some(&tainted),
            ..*self
        };
        // Each part is read for an occurrence first, so that what an error
        // names is the type former wherever there is one.
        let chosen = |run: &Run<'_, 'r>, value: Value<'r>| match run.occurs(value, at)? {
            Some(hit) => Ok(Some(hit)),
            None => strict.occurs(value, at),
        };
        let scrutinee = Value::Rigid(*head, Spine::of(self.cx.region(), before));
        if let Some(found) = chosen(self, scrutinee)? {
            return Ok(Some(under_match(found, IN_THE_SCRUTINEE)));
        }
        // The type of the `match` stands under one binder, the scrutinee.
        let motive = eval_at(
            self.cx,
            &env.push(self.cx.region(), scrutinee),
            data.motive,
            at.depth,
        )?;
        if let Some(found) = chosen(self, motive)? {
            return Ok(Some(under_match(found, IN_THE_MOTIVE)));
        }
        if self.walking.borrow().contains(id) {
            return Ok(Some(Reason::new(hit, AGAIN)));
        }
        self.walking.borrow_mut().push(*id);
        let found = self.in_branches(&data, env, &strict, at);
        self.walking.borrow_mut().pop();
        found
    }

    /// The branches of a stuck `match` that rule 8 opened: the hypotheses of
    /// each hold nothing being defined, and its body is positive. A branch
    /// body stands under the fields of its constructor and then its
    /// hypotheses, each a fresh variable of its own, which rule 8 reads as
    /// holding nothing being defined.
    fn in_branches(
        &self,
        data: &MatchData,
        env: &Env<'r>,
        strict: &Run<'_, 'r>,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let store = self.cx.store();
        for branch in store.branches(data.branches).to_vec() {
            let fields = match branch.ctor {
                Some(ctor) => {
                    let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                    store.telescope_len(decl.own_fields)
                }
                // A tuple branch binds every field of the tuple, and the names
                // its pattern wrote are what says how many there are.
                None => count(store.names(branch.names).len()),
            };
            let mut inner = *env;
            let mut level = at.level;
            for _ in 0..fields {
                inner = inner.push(self.cx.region(), Value::var(level));
                self.bind(level, Bound::Clean);
                level = Lvl(level.0.saturating_add(1));
            }
            // The hypotheses stand after the fields (`lang.md` 2.6).
            let hypotheses = store
                .telescope(branch.hypotheses)
                .ok_or(CoreError::BadId)?
                .to_vec();
            for hypothesis in hypotheses {
                let ty = eval_at(self.cx, &inner, hypothesis.ty, at.depth)?;
                let here = At { level, ..at };
                if let Some(found) = strict.occurs(ty, here)? {
                    return Ok(Some(under_match(found, IN_THE_MOTIVE)));
                }
                inner = inner.push(self.cx.region(), Value::var(level));
                self.bind(level, Bound::Clean);
                level = Lvl(level.0.saturating_add(1));
            }
            let body = eval_at(self.cx, &inner, branch.body, at.depth)?;
            if let Some(reason) = self.positive(body, At { level, ..at })? {
                return Ok(Some(reason));
            }
        }
        // A catch-all stands under no binder: its name is the scrutinee.
        if let Some(body) = data.default {
            let body = eval_at(self.cx, env, body, at.depth)?;
            return self.positive(body, at);
        }
        Ok(None)
    }

    /// The variables in scope whose type holds what the run looks for, with
    /// what it holds there. A variable the walk knows nothing of is counted
    /// among them, so that rule 8 refuses rather than guesses.
    fn tainted(&self, at: At) -> Result<Vec<(Lvl, Hit)>, CoreError> {
        let scope = self.scope.borrow().clone();
        let mut tainted = Vec::new();
        for level in 0..at.level.0 {
            let found = match scope.get(level as usize).cloned().flatten() {
                Some(Bound::Clean) => None,
                Some(Bound::Typed(ty)) => self.occurs(ty, at)?,
                None => Some(Hit::Hidden),
            };
            if let Some(hit) = found {
                tainted.push((Lvl(level), hit));
            }
        }
        Ok(tainted)
    }

    /// Says what the walk knows of the variable at `level`.
    fn bind(&self, level: Lvl, bound: Bound<'r>) {
        let mut scope = self.scope.borrow_mut();
        let place = level.0 as usize;
        if scope.len() <= place {
            scope.resize(place.saturating_add(1), None);
        }
        if let Some(slot) = scope.get_mut(place) {
            *slot = Some(bound);
        }
    }

    /// Rule 9: a call of a definition whose body the walk stands in, as
    /// `Tuple(m, T)` in the body of `Tuple`. It is not opened again: an
    /// argument for a parameter the definition uses positively is checked by
    /// these rules, and every other one holds nothing being defined, read as
    /// rule 8 reads a scrutinee. Where the body may name a type of the group,
    /// it is read once more with its parameters as variables, so that a
    /// branch this call takes and the opening above did not is read too
    /// (`lang.md` 2.4).
    fn through_itself(
        &self,
        callee: Callee<'r>,
        spine: &Spine<'r>,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let binders = callee.binders(self.cx)?;
        let args = match (spine.as_slice(), &binders) {
            ([Elim::App(args)], Some(binders)) if args.len() == binders.len() => args,
            // A call applied to fewer or more arguments than the definition
            // takes is read as any call stuck on its head (rule 7).
            _ => {
                return Ok(self
                    .occurs_in_spine(spine, at)?
                    .map(|hit| Reason::new(hit, STUCK)));
            }
        };
        let table = self.polarity_of(callee)?;
        for (place, arg) in args.iter().enumerate() {
            if table.get(place).copied().unwrap_or(false) {
                if let Some(reason) = self.positive(*arg, at)? {
                    return Ok(Some(reason));
                }
            } else if let Some(hit) = self.chooses(*arg, at)? {
                let mut reason = Reason::new(hit, IN_A_PARAMETER_OF_ITSELF);
                if let Callee::Global(id) = callee {
                    reason = reason.by_function(id);
                }
                if let Some(binder) = binders.as_ref().and_then(|list| list.get(place)) {
                    reason = reason.at_parameter(binder.name);
                }
                return Ok(Some(reason));
            }
        }
        if let Looking::Types(_) = self.look {
            let may_hold = match callee {
                Callee::Global(id) => self.may_hold(id)?,
                // What a local function holds is read off the values it was
                // made with, which no table of names says.
                Callee::Fix(..) => true,
            };
            if may_hold {
                return self.body_of(callee, at.level.0);
            }
        }
        Ok(None)
    }

    /// What of the run's target a value holds where nothing being defined may
    /// stand: an occurrence, or a variable whose type holds one, as rule 8
    /// reads a scrutinee.
    fn chooses(&self, value: Value<'r>, at: At) -> Result<Option<Hit>, CoreError> {
        if let Some(hit) = self.occurs(value, at)? {
            return Ok(Some(hit));
        }
        let tainted = self.tainted(at)?;
        let opened = RefCell::new(Vec::new());
        let read = RefCell::new(Read::default());
        let strict = Run {
            opened: &opened,
            read: &read,
            skip_params: false,
            strict: Some(&tainted),
            ..*self
        };
        strict.occurs(value, at)
    }

    /// Which parameters a definition that calls itself uses positively: its
    /// body, read with every parameter a variable, holds the variable only
    /// where these rules let a type stand, each call of itself read by
    /// rule 9 with the table as it stands. Every parameter starts used
    /// positively, and each round takes away the ones that fail, until a
    /// round takes none (`lang.md` 2.4).
    ///
    /// # Cost
    ///
    /// For each parameter still used positively, one walk of the body, each
    /// round; a parameter is taken away at most once, so at most as many
    /// rounds as parameters and one more. Kept for the check of the group
    /// where no other table or body was being found.
    fn polarity_of(&self, callee: Callee<'r>) -> Result<Vec<bool>, CoreError> {
        let id = callee.opened();
        {
            let tables = self.tables.borrow();
            if let Some(found) = tables.done.get(&id).or_else(|| tables.assumed.get(&id)) {
                return Ok(found.clone());
            }
        }
        let arity = callee.binders(self.cx)?.map_or(0, |list| list.len());
        if let Callee::Fix(fix, _) = callee {
            let entry = (fix, callee.captured());
            let mut tables = self.tables.borrow_mut();
            if !tables.fixes.contains(&entry) {
                tables.fixes.push(entry);
            }
        }
        // The parameters of a local function stand after the values it was
        // made with, which its table reads as variables: they hold no
        // parameter, and the table is one for every place the function is
        // made (`lang.md` 2.4).
        let base = callee.captured();
        let mut table = vec![true; arity];
        {
            let mut tables = self.tables.borrow_mut();
            tables.assumed.insert(id, table.clone());
            tables.busy = tables.busy.saturating_add(1);
        }
        let found = loop {
            let mut changed = false;
            for place in 0..arity {
                if !table.get(place).copied().unwrap_or(false) {
                    continue;
                }
                let level = Lvl(base.saturating_add(count(place)));
                if self
                    .probe(callee, Looking::Param(level), true, 0)?
                    .is_some()
                {
                    if let Some(flag) = table.get_mut(place) {
                        *flag = false;
                    }
                    self.tables.borrow_mut().assumed.insert(id, table.clone());
                    changed = true;
                }
            }
            if !changed {
                break table;
            }
        };
        let mut tables = self.tables.borrow_mut();
        tables.assumed.remove(&id);
        tables.busy = tables.busy.saturating_sub(1);
        if tables.busy == 0 {
            tables.done.insert(id, found.clone());
        }
        Ok(found)
    }

    /// Whether the body of a definition that calls itself, read with its
    /// parameters as variables, holds a type of the group only where it may
    /// stand: `None` where it does. A call of itself met in the body is read
    /// by rule 9, which takes the body to be positive while it is read. A
    /// local function's body is read with the values it was made with, so
    /// what is found of it is kept only while it is read.
    fn body_of(&self, callee: Callee<'r>, above: u32) -> Result<Option<Reason>, CoreError> {
        let id = callee.opened();
        if let Some(found) = self.tables.borrow().bodies.get(&id) {
            return Ok(*found);
        }
        {
            let mut tables = self.tables.borrow_mut();
            tables.bodies.insert(id, None);
            tables.busy = tables.busy.saturating_add(1);
        }
        let found = self.probe(callee, self.look, false, above)?;
        let mut tables = self.tables.borrow_mut();
        tables.busy = tables.busy.saturating_sub(1);
        let local = matches!(callee, Callee::Fix(..));
        if (tables.busy == 0 && !local) || found.is_some() {
            tables.bodies.insert(id, found);
        } else {
            tables.bodies.remove(&id);
        }
        Ok(found)
    }

    /// The walk of the body of a definition that calls itself, applied to a
    /// variable for each of its parameters, each typed as its binder, for
    /// `look`. A local function is made with the values it was made with,
    /// or, with `fresh`, with a variable for each of them, below its
    /// parameters. The walk has a scope, a memo and a stack of its own, and
    /// shares the tables of rule 9.
    fn probe(
        &self,
        callee: Callee<'r>,
        look: Looking<'_>,
        fresh: bool,
        above: u32,
    ) -> Result<Option<Reason>, CoreError> {
        let (head, telescope, env) = match callee {
            Callee::Global(id) => {
                let Some((telescope, _)) = function_params(self.cx, id)? else {
                    return Ok(Some(Reason::new(Hit::Hidden, STUCK)));
                };
                let head = crate::make::global_value(self.cx, id)?;
                (head, telescope, Env::empty())
            }
            Callee::Fix(id, made_in) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                let env = match fresh {
                    true => {
                        let mut env = Env::empty();
                        for level in 0..made_in.level().0 {
                            env = env.push(self.cx.region(), Value::var(Lvl(level)));
                        }
                        env
                    }
                    false => made_in,
                };
                let head = crate::eval::fix_value(self.cx, id, &env, 0)?;
                (head, data.telescope, env)
            }
        };
        // The parameters stand above every variable the values a local
        // function was made with may name: those of the walk that made it.
        let base = match (callee, fresh) {
            (Callee::Fix(..), false) => env.level().0.max(above),
            _ => env.level().0,
        };
        let mut under = env;
        let mut open = Vec::new();
        let mut vars: Vec<Value<'r>> = Vec::new();
        for (step, binder) in self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .enumerate()
        {
            let ty = eval_at(self.cx, &under, binder.ty, 0)?;
            open.push((*binder, ty));
            let var = Value::var(Lvl(base.saturating_add(count(step))));
            vars.push(var);
            under = under.push(self.cx.region(), var);
        }
        let next = base.saturating_add(count(vars.len()));
        let call = apply_at(self.cx, head, self.cx.region().run(vars), 0)?;
        let opened = RefCell::new(Vec::new());
        let read = RefCell::new(Read::default());
        let scope = RefCell::new(
            (0..base)
                .map(|_| None)
                .chain(
                    open.iter()
                        .map(|(_, ty): &(Binder, Value<'r>)| Some(Bound::Typed(*ty))),
                )
                .collect::<Vec<_>>(),
        );
        let walking = RefCell::new(Vec::new());
        let inside = RefCell::new(Vec::new());
        let run = Run {
            cx: self.cx,
            info: self.info,
            look,
            opened: &opened,
            read: &read,
            skip_params: false,
            scope: &scope,
            walking: &walking,
            strict: None,
            inside: &inside,
            tables: self.tables,
        };
        run.positive(call, At::field(next))
    }

    /// Gives the binders a closure opened at `at`, in order, their types.
    fn bind_typed(&self, at: At, binders: &[OpenBinder<'r>]) {
        for (step, binder) in binders.iter().enumerate() {
            let level = Lvl(at.level.0.saturating_add(count(step)));
            self.bind(level, Bound::Typed(binder.ty));
        }
    }

    /// Rule 6: a global with no body, applied. It is taken to be positive in
    /// the arguments whose binder is a `Type`, which is what `Pointer(Self)`
    /// needs, and nothing may occur in the others but in the parameters of a
    /// constructor: those repeat the type the value has there, which the
    /// arguments before it fix, so `Access(at, .Uninitialized)` over a cell of
    /// `Option(Self)` passes (`lang.md` 2.4).
    fn in_declared(
        &self,
        id: GlobalId,
        spine: &Spine<'r>,
        hit: Hit,
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        let refused = Ok(Some(Reason::new(hit, STUCK)));
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (ty, has_body) = (decl.ty, decl.has_body());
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
            let is_type = matches!(force_at(self.cx, binder.ty, at.depth)?, Value::Sort(..));
            if is_type && !self.reads_positively(id, place) {
                if let Some(hit) = self.occurs(*arg, at)? {
                    return Ok(Some(Reason::new(hit, NOT_READ_POSITIVELY).by_function(id)));
                }
            } else if is_type {
                if let Some(reason) = self.positive(*arg, at)? {
                    return Ok(Some(reason));
                }
            } else if let Some(hit) = self.skipping_params().occurs(*arg, at)? {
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
        elem: &Value<'r>,
        others: &[Value<'r>],
        at: At,
    ) -> Result<Option<Reason>, CoreError> {
        for other in others {
            if let Some(hit) = self.occurs(*other, at)? {
                return Ok(Some(Reason::new(hit, NOT_AN_ELEMENT)));
            }
        }
        self.positive(*elem, at)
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
    fn occurs(&self, value: Value<'r>, at: At) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        let value = force_at_with(self.cx, value, at.depth, Unfolding::No)?;
        match value {
            Value::TypeCon(id, args, ..) => {
                if self.look.has_type(id) {
                    return Ok(Some(Hit::Type(id)));
                }
                self.occurs_in_all(&args, at)
            }
            Value::Ctor(id, args, ..) => {
                // Where nothing being defined may stand, a value of a type of
                // the group may not either (rule 8).
                if self.strict.is_some() {
                    let former = self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
                    if self.look.has_type(former.type_con) {
                        return Ok(Some(Hit::Type(former.type_con)));
                    }
                }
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
                if let Some(hit) = self.strictly_at(&head)? {
                    return Ok(Some(hit));
                }
                // A built-in form of memory holds its parts.
                if let Head::Form(form) = &head
                    && let Some(hit) = self.occurs_in_all(&form.values(), at)?
                {
                    return Ok(Some(hit));
                }
                self.occurs_in_spine(&spine, at)
            }
            Value::Flex(_, spine) => {
                if self.strict.is_some() {
                    return Ok(Some(Hit::Hidden));
                }
                self.occurs_in_spine(&spine, at)
            }
            // A definition is opened, which is what `lang.md` 2.4 asks for: a
            // name that stands for a type former opens to it, and `Not(Self)`
            // is caught. One the walk already stands inside is read as its
            // head instead: the opening above walked its body, and all this
            // call changes is the arguments.
            Value::Unfold(head, spine, work) => {
                // Where nothing being defined may stand, neither may a call of
                // a definition whose type or body holds it (rule 8).
                if let UnfoldHead::Global(id, ..) = &head
                    && self.strict.is_some()
                    && self.may_hold(*id)?
                {
                    return Ok(Some(Hit::Global(*id)));
                }
                // What the call opens to is made of what its definition
                // names and of what it is given: a definition that names
                // nothing the run looks for, and is given nothing that
                // holds it, opens to nothing that holds it.
                if let UnfoldHead::Global(id, ..) = &head
                    && !self.may_hold(*id)?
                    && self.occurs_in_spine(&spine, at)?.is_none()
                {
                    return Ok(None);
                }
                if !self.enter(Opened::of(&head)) {
                    return self.occurs_in_spine(&spine, at);
                }
                let shared = Shared::Call(head, spine);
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
                    if let Some(hit) = self.occurs(binder.ty, inner)? {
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
                    if let Some(hit) = self.occurs(binder.ty, inner)? {
                        return Ok(Some(hit));
                    }
                }
                Ok(None)
            }
            Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => Ok(None),
            Value::Array(parts) => self.occurs_in_all(&[parts.0, parts.1], at),
        }
    }

    /// What the head of a stuck value holds where nothing being defined may
    /// stand (rule 8): a variable whose type holds it, a global whose type
    /// or body holds it, or a head whose type the walk does not read. Nothing
    /// outside rule 8.
    fn strictly_at(&self, head: &Head<'r>) -> Result<Option<Hit>, CoreError> {
        let Some(tainted) = self.strict else {
            return Ok(None);
        };
        match head {
            Head::Var(level) => Ok(tainted
                .iter()
                .find(|(at, _)| at == level)
                .map(|(_, hit)| *hit)),
            Head::Global(id, ..) => Ok(self.may_hold(*id)?.then_some(Hit::Global(*id))),
            Head::Form(_) => Ok(None),
            Head::Fix(..) | Head::Decided(_) | Head::Bound(..) | Head::Cast(_) | Head::Ap(_) => {
                Ok(Some(Hit::Hidden))
            }
        }
    }

    /// The first occurrence in a list of values.
    fn occurs_in_all(&self, values: &[Value<'r>], at: At) -> Result<Option<Hit>, CoreError> {
        for value in values {
            if let Some(hit) = self.occurs(*value, at)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// The first occurrence in what waits on a stuck value.
    fn occurs_in_spine(&self, spine: &Spine<'r>, at: At) -> Result<Option<Hit>, CoreError> {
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
    fn occurs_in_match(
        &self,
        id: MatchId,
        env: &Env<'r>,
        at: At,
    ) -> Result<Option<Hit>, CoreError> {
        let at = at.deeper()?;
        let shared = Shared::Match(id, *env);
        if let Some(found) = self.read_before(&shared) {
            return Ok(found);
        }
        self.read_once(shared, |run| run.occurs_in_branches(id, env, at))
    }

    /// The same, read the first time under the definitions the walk stands
    /// inside.
    fn occurs_in_branches(
        &self,
        id: MatchId,
        env: &Env<'r>,
        at: At,
    ) -> Result<Option<Hit>, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        for branch in branches {
            let bound = match branch.ctor {
                Some(ctor) => {
                    let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                    self.cx.store().telescope_len(decl.own_fields)
                }
                // A tuple branch binds every field of the tuple, and the names
                // its pattern wrote are what says how many there are.
                None => count(self.cx.store().names(branch.names).len()),
            };
            // The hypotheses stand after the fields (`lang.md` 2.6).
            let bound = bound.saturating_add(self.cx.store().telescope_len(branch.hypotheses));
            let mut inner = *env;
            for _ in 0..bound {
                inner = inner.push(self.cx.region(), Value::var(inner.level()));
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
    ///
    /// The globals it opened come back with it, in order. A call of a global
    /// whose body the walk stands in already is not opened: rule 9 reads it.
    fn head(&self, value: Value<'r>, at: At) -> Result<(Value<'r>, Vec<Opened>), CoreError> {
        let mut value = value;
        let mut depth = at.depth;
        let mut opened: Vec<Opened> = Vec::new();
        let mut globals = Vec::new();
        loop {
            if depth >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            depth = depth.saturating_add(1);
            value = force_at_with(self.cx, value, depth, Unfolding::No)?;
            let Value::Unfold(head, _, work) = &value else {
                return Ok((value, globals));
            };
            let what = Opened::of(head);
            if opened.contains(&what) {
                return Ok((value, globals));
            }
            if let UnfoldHead::Global(..) | UnfoldHead::Fix(..) = head {
                if self.inside.borrow().contains(&what) {
                    return Ok((value, globals));
                }
                globals.push(what);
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
    /// name anything. Under rule 8 the type of each global is read too, and
    /// the run has a `Read` of its own.
    fn may_hold(&self, id: GlobalId) -> Result<bool, CoreError> {
        let Looking::Types(_) = self.look else {
            return Ok(false);
        };
        if let Some(&known) = self.read.borrow().holds.get(&id) {
            return Ok(known);
        }
        let mut seen: IdSet<GlobalId> = IdSet::default();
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
    /// or an unknown, and the globals it names, read once for the run. Under
    /// rule 8 its type is read with its body.
    fn names_of(&self, id: GlobalId) -> Result<(bool, Vec<GlobalId>), CoreError> {
        if let Some(known) = self.read.borrow().names.get(&id) {
            return Ok(known.clone());
        }
        let store = self.cx.store();
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let mut names_one = false;
        let mut named = Vec::new();
        let mut seen: IdSet<TermId> = IdSet::default();
        let mut todo: Vec<TermId> = decl.body().into_iter().collect();
        if self.strict.is_some() {
            todo.push(decl.ty);
        }
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            let node = store.term(at).ok_or(CoreError::BadId)?;
            match node {
                Term::TypeCon(former, ..) if self.look.has_type(former) => names_one = true,
                Term::Meta(_) => names_one = true,
                Term::Global(other, ..) => named.push(other),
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
    fn read_before(&self, shared: &Shared<'r>) -> Option<Option<Hit>> {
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
        shared: Shared<'r>,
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
    fn skipping_params(&self) -> Run<'_, 'r> {
        Run {
            skip_params: true,
            ..*self
        }
    }

    /// The binders of a closure, with a fresh variable for each one. The
    /// variables stand above every variable in scope, so none of them is the
    /// parameter the run may be looking for.
    fn open(
        &self,
        closure: &Closure<'r>,
        at: At,
    ) -> Result<(Vec<OpenBinder<'r>>, Vec<Value<'r>>), CoreError> {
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
/// a value under fresh variables, where it stands, and the type of each
/// variable in scope there, by level.
struct Field<'r> {
    binder: Binder,
    ty: Value<'r>,
    at: At,
    scope: Vec<Option<Bound<'r>>>,
}

/// Every field of every constructor of a type former, in declaration order.
/// The parameters of the type and the fields before each one are fresh
/// variables, the parameter of place `i` at level `i`.
fn fields_of<'r>(cx: &Cx<'r>, id: TypeConId) -> Result<Vec<Field<'r>>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let (params, ctors) = (decl.own_params, decl.ctors.clone());
    let (opened, env) = open_binders(cx, params, &Env::empty(), 0)?;
    let outer: Vec<Option<Bound>> = opened
        .into_iter()
        .map(|(_, ty)| Some(Bound::Typed(ty)))
        .collect();
    let mut fields = Vec::new();
    for ctor in ctors {
        let telescope = cx
            .signature()
            .ctor(ctor)
            .ok_or(CoreError::BadId)?
            .own_fields;
        let (open, _) = open_binders(cx, telescope, &env, 0)?;
        let mut scope = outer.clone();
        for (place, (binder, ty)) in open.into_iter().enumerate() {
            fields.push(Field {
                binder,
                ty,
                at: At::field(env.len().saturating_add(count(place))),
                scope: scope.clone(),
            });
            scope.push(Some(Bound::Typed(ty)));
        }
    }
    Ok(fields)
}

/// The parameters of a global whose type is a function type: the telescope
/// and its binders. `None` for any other global.
fn function_params<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
) -> Result<Option<(TelescopeId, Vec<Binder>)>, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    let Some(Term::Pi(telescope, _, _)) = cx.store().term(decl.ty) else {
        return Ok(None);
    };
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    Ok(Some((telescope, binders)))
}

/// Every binder of a telescope with its type evaluated, and the environment
/// that gives each one a fresh variable.
fn open_binders<'r>(
    cx: &Cx<'r>,
    telescope: TelescopeId,
    env: &Env<'r>,
    depth: u32,
) -> Result<(Vec<(Binder, Value<'r>)>, Env<'r>), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut open = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        open.push((binder, ty));
        env = env.push(cx.region(), Value::var(env.level()));
    }
    Ok((open, env))
}

/// How many parameters of its type a constructor is applied to before its
/// fields.
fn ctor_params<'r>(cx: &Cx<'r>, id: CtorId) -> Result<usize, CoreError> {
    let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
    Ok(params_of(cx, decl.type_con)?.len())
}

/// The parameters of a type former.
fn params_of<'r>(cx: &Cx<'r>, id: TypeConId) -> Result<Vec<Binder>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    Ok(cx
        .store()
        .telescope(decl.own_params)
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
fn fill_positive_params<'r>(
    cx: &Cx<'r>,
    group: &[TypeConId],
    info: &mut CheckInfo,
    tables: &RefCell<Tables>,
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
                let scope = RefCell::new(Vec::new());
                let walking = RefCell::new(Vec::new());
                let inside = RefCell::new(Vec::new());
                let run = Run {
                    cx,
                    info,
                    look: Looking::Param(Lvl(place)),
                    opened: &opened,
                    read: &read,
                    skip_params: false,
                    scope: &scope,
                    walking: &walking,
                    strict: None,
                    inside: &inside,
                    tables,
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

/// Writes the table of the parameters each member of `group` uses
/// positively, for the members that call a member of the group and whose
/// declared type ends in a sort: the greatest table of rule 9 of `lang.md`
/// 2.4, which the kernel checks as a post-fixpoint and reads at every call
/// of the member it meets in a field (`compiler.md` 3.4). Another member
/// gets an empty table.
///
/// # Cost
///
/// For each such member, the rounds of [`Run::polarity_of`]: at most one
/// walk of its body per parameter per round, and one round more.
///
/// # Mirrors
///
/// `lus_kernel::positivity::check_polarity` checks this again.
///
/// # Called by
///
/// `lus_elab::passes::passes_of`.
pub fn fill_polarity<'r>(
    cx: &Cx<'r>,
    info: &mut CheckInfo,
    group: &[GlobalId],
    recursive: bool,
) -> Result<(), CoreError> {
    let tables = RefCell::new(Tables::default());
    let mut found = Vec::with_capacity(group.len());
    for &id in group {
        let gives_a_type = recursive && gives_a_sort(cx, id)?;
        let table = if gives_a_type {
            let opened = RefCell::new(Vec::new());
            let read = RefCell::new(Read::default());
            let scope = RefCell::new(Vec::new());
            let walking = RefCell::new(Vec::new());
            let inside = RefCell::new(Vec::new());
            let run = Run {
                cx,
                info,
                look: Looking::Param(Lvl(0)),
                opened: &opened,
                read: &read,
                skip_params: false,
                scope: &scope,
                walking: &walking,
                strict: None,
                inside: &inside,
                tables: &tables,
            };
            run.polarity_of(Callee::Global(id))?
        } else {
            Vec::new()
        };
        found.push((id, table));
    }
    for (id, table) in found {
        info.of_global_mut(id).polarity = table;
    }
    // The local functions in the bodies of the group that give a type: a
    // walk that meets a call of one in its own body reads it by its table.
    for &id in group {
        let Some(body) = cx.signature().global(id).and_then(|decl| decl.body()) else {
            continue;
        };
        for (fix, captured) in local_type_functions(cx, body)? {
            let entry = (fix, captured);
            let mut known = tables.borrow_mut();
            if !known.fixes.contains(&entry) {
                known.fixes.push(entry);
            }
        }
    }
    write_fix_tables(cx, info, &tables)
}

/// Whether the declared type of a global ends in a sort, under the binders
/// of its function types.
fn gives_a_sort<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<bool, CoreError> {
    let store = cx.store();
    let mut at = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
    loop {
        match store.term(at) {
            Some(Term::Sort(..)) => return Ok(true),
            Some(Term::Pi(_, body, _)) => at = body,
            _ => return Ok(false),
        }
    }
}

/// True when every field of every constructor is positive in what the run
/// looks for.
fn uses_positively<'r>(run: &Run<'_, 'r>, id: TypeConId) -> Result<bool, CoreError> {
    for field in fields_of(run.cx, id)? {
        *run.scope.borrow_mut() = field.scope;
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

/// A refusal of rule 8, which names the global it found, when it found one.
fn under_match(hit: Hit, rule: &'static str) -> Reason {
    let reason = Reason::new(hit, rule);
    match hit {
        Hit::Global(id) => reason.by_function(id),
        _ => reason,
    }
}

/// LUS5004 where the type of the field stands: the field, what occurred in it,
/// the rule that refused it, and what that rule names.
fn error_at<'r>(cx: &Cx<'r>, binder: &Binder, reason: Reason) -> Result<CheckError, CoreError> {
    let origin = cx.store().origin(binder.ty).ok_or(CoreError::BadId)?;
    let mut error = CheckError::new(origin, CheckCode::NotStrictlyPositive)
        .with("field", Datum::Name(binder.name));
    // Only the table of positive parameters looks for a variable, and it
    // reports no error, so every occurrence an error shows is a type former.
    // A global rule 8 found is named as the function, and a head whose type
    // is not read is named by the rule alone.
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
