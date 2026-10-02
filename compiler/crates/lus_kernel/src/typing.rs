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

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::check::Kind;
use lus_core::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, Lvl, MatchId};
use lus_core::ids::{Origin, PlaceId, TelescopeId, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::Written;
use lus_core::term::{Binder, FixKind, Form, LendKind, PiClass, Range, SortClass, Term, Unfold};

use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf, whnf_term};
use crate::level::Level;
use crate::strict;
use crate::value::{Closure, Elim, Env, PlaceValue, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, action, arith, cells, class, ending, forms, matching, size};

/// One local in scope: its type, and its value when it is defined, as a
/// `let` is or as a `match` defines the variables its unification bound
/// (`lang.md` 2.6). A local has the class of its type, so it carries none.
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
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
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
    /// class `0`. A parameter, a loop state.
    ByType,
    /// Never a runtime variable: a binder written `0`, or the name a local
    /// function calls itself by, which is a code address.
    Closed,
    /// A key: never a runtime variable, and a value form at each instance,
    /// so another key may be given it (`lang.md` 2.15).
    Key,
    /// Closed when this term, read among the locals below this level, is: a
    /// binding of that value, which is transparent (`lang.md` 2.7), or a name
    /// a pattern binds from that scrutinee.
    As(TermId, Lvl),
}

/// The locals in scope, the first bound first, and the kind of position the
/// walk stands in. A local's de Bruijn level is its place in the list.
#[derive(Clone, Debug, Default)]
pub struct Context {
    locals: Vec<Rc<Local>>,
    /// The value of each local, the last bound first: its definition, or the
    /// variable of its level. Terms under this context evaluate in it.
    env: Env,
    position: Position,
    /// How each local stands to the rule of closed terms, the first bound
    /// first.
    closedness: Vec<Closedness>,
    /// Whether a branch of an enclosing `match` gave each local its
    /// definition, the first bound first.
    refined: Vec<bool>,
    /// True inside the body of a tracked function, which emits no code and
    /// ends (`lang.md` 2.5, 2.8).
    tracked_function: bool,
    /// The kind of the function type that the function about to be typed is
    /// checked against, when it is written where one is expected.
    opens: Option<Kind>,
}

impl Context {
    /// The context with no local, where every global's type is checked.
    pub fn new() -> Self {
        Context::default()
    }

    /// This context with one more local, bound last.
    pub fn push(&self, local: Local) -> Self {
        self.push_noted(local, None, None)
    }

    /// This context with one more local, bound last, that is the twin of
    /// `place`: the content of that cell from here on (`lang.md` 2.10).
    pub fn push_twin(&self, local: Local, place: PlaceValue) -> Self {
        let place = self.env.resolve(&place);
        self.push_noted(local, Some(Rc::new(place)), None)
    }

    /// This context with one more local, bound last, that is the twin of
    /// `place` and holds the value of the full cell: the content is
    /// `.Init` of the local, given as `content` (`lang.md` 2.14).
    pub fn push_twin_holding(
        &self,
        local: Local,
        place: PlaceValue,
        closedness: Closedness,
        content: Value,
    ) -> Self {
        let place = self.env.resolve(&place);
        let mut cx = self.push_noted(local, Some(Rc::new(place)), Some(content));
        if let Some(last) = cx.closedness.last_mut() {
            *last = closedness;
        }
        cx
    }

    fn push_noted(
        &self,
        local: Local,
        twin_of: Option<Rc<PlaceValue>>,
        content: Option<Value>,
    ) -> Self {
        let value = match &local.definition {
            Some(value) => value.clone(),
            None => Value::var(self.depth()),
        };
        // A local whose type is a lend stands for the cell that type names:
        // `.deref` of it is that cell (`lang.md` 4.6).
        let lends = match local.ty.kind() {
            ValueKind::Ref(_, cell) | ValueKind::Mut(_, cell) => Some(Rc::new(cell.clone())),
            _ => None,
        };
        let mut locals = self.locals.clone();
        locals.push(Rc::new(local));
        let mut closedness = self.closedness.clone();
        closedness.push(Closedness::ByType);
        let mut refined = self.refined.clone();
        refined.push(false);
        Context {
            locals,
            env: match (twin_of, content) {
                (Some(place), Some(content)) => {
                    self.env.push_twin_holding(value, (*place).clone(), content)
                }
                (twin_of, _) => self.env.push_noted(value, twin_of, lends),
            },
            position: self.position,
            closedness,
            refined,
            tracked_function: self.tracked_function,
            opens: None,
        }
    }

    /// This context with one more local that is the twin of `place`, and
    /// that stands to the rule of closed terms as `closedness` says.
    pub fn push_twin_as(&self, local: Local, place: PlaceValue, closedness: Closedness) -> Self {
        let mut cx = self.push_twin(local, place);
        if let Some(last) = cx.closedness.last_mut() {
            *last = closedness;
        }
        cx
    }

    /// The place the local at `lvl` is a twin of, when it is one.
    pub fn twin_at(&self, lvl: Lvl) -> Option<PlaceValue> {
        self.env.notes(lvl).0.map(|place| (*place).clone())
    }

    /// The locals in scope, the first bound first.
    pub fn locals(&self) -> impl Iterator<Item = &Local> {
        self.locals.iter().map(|local| &**local)
    }

    /// This context with one more local, bound last, that stands to the rule
    /// of closed terms as `closedness` says.
    pub fn push_as(&self, local: Local, closedness: Closedness) -> Self {
        let mut cx = self.push(local);
        if let Some(last) = cx.closedness.last_mut() {
            *last = closedness;
        }
        cx
    }

    /// How the local at `lvl` stands to the rule of closed terms. A level out
    /// of scope is read by its type, which then refuses it.
    pub fn closedness(&self, lvl: Lvl) -> Closedness {
        self.closedness
            .get(lvl.0 as usize)
            .copied()
            .unwrap_or(Closedness::ByType)
    }

    /// This context, with each of its locals standing to the rule of closed
    /// terms as the one at the same level of `other` does: what a context
    /// read again under new definitions keeps.
    pub fn closedness_of(&self, other: &Context) -> Self {
        let mut cx = self.clone();
        for (at, closedness) in cx.closedness.iter_mut().enumerate() {
            if let Some(&found) = other.closedness.get(at) {
                *closedness = found;
            }
        }
        cx
    }

    /// True when a branch of an enclosing `match` gave the local at `lvl` its
    /// definition. From there on the local stands for that value in the whole
    /// context, and is no variable a later branch defines again (`lang.md`
    /// 2.6).
    pub fn refined(&self, lvl: Lvl) -> bool {
        self.refined.get(lvl.0 as usize).copied().unwrap_or(false)
    }

    /// This context, with the locals at `levels` marked as defined by a
    /// branch, as [`Context::refined`] reads them.
    pub(crate) fn with_refined(&self, levels: impl IntoIterator<Item = Lvl>) -> Self {
        let mut cx = self.clone();
        for lvl in levels {
            if let Some(slot) = cx.refined.get_mut(lvl.0 as usize) {
                *slot = true;
            }
        }
        cx
    }

    /// How many locals are in scope: the level the next one gets.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.locals.len()).unwrap_or(u32::MAX))
    }

    /// The local at the level `lvl`, or `None` when it is not in scope.
    pub fn at_level(&self, lvl: Lvl) -> Option<&Local> {
        self.locals.get(lvl.0 as usize).map(|local| &**local)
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
    /// is in the program, so what a binder of class `*` is given there is
    /// only mentioned.
    pub fn under(&self, class: Class) -> Self {
        match (self.position, class) {
            (_, Class::Zero) | (Position::Tracked, Class::Many) => self.erased(),
            (Position::Runtime, Class::Tracked) => self.with_position(Position::Tracked),
            _ => self.clone(),
        }
    }

    /// The class a value built in this position is held at (`lang.md` 2.4):
    /// its fields are held as the fields of a value of that class are.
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
    pub fn tracked_function(&self) -> Self {
        Context {
            position: Position::Tracked,
            tracked_function: true,
            ..self.clone()
        }
    }

    /// A context with no local that stands where this one does: at the same
    /// position, and inside the body of a tracked function when this one
    /// is. A context read again under new definitions starts from it, so
    /// that a branch of a tracked function is still the body of one
    /// (`lang.md` 2.5).
    pub(crate) fn emptied(&self) -> Self {
        Context {
            position: self.position,
            tracked_function: self.tracked_function,
            ..Context::default()
        }
    }

    /// The same locals, with the kind of function type that the function
    /// about to be typed is checked against.
    fn opening(&self, kind: Option<Kind>) -> Self {
        Context {
            opens: kind,
            ..self.clone()
        }
    }

    /// The same locals, with the local at `lvl` standing to the rule of
    /// closed terms as `closedness` says.
    pub(crate) fn with_closedness(&self, lvl: Lvl, closedness: Closedness) -> Self {
        let mut cx = self.clone();
        if let Some(slot) = cx.closedness.get_mut(lvl.0 as usize) {
            *slot = closedness;
        }
        cx
    }
}

/// The place of a term, for a refusal or a level constraint.
fn place(kernel: &Kernel, term: TermId) -> Origin {
    kernel.store.origin(term).unwrap_or(Origin::CHECKER)
}

/// The type of `term` in `cx`, after its subterms are checked.
pub fn type_of(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Value, Refusal> {
    let at = place(kernel, term);
    enter(kernel, at)?;
    let found = type_of_term(kernel, cx, term, at);
    leave(kernel);
    found
}

fn type_of_term(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    match node {
        Term::Form(_) => forms::type_of_form(kernel, cx, term, at),
        Term::Array(elem, len) => cells::array_type(kernel, cx, elem, len, at),
        Term::Ref(ty, cell) => cells::lend_type(kernel, cx, ty, cell, LendKind::Ref, at),
        Term::Mut(ty, cell) => cells::lend_type(kernel, cx, ty, cell, LendKind::Mut, at),
        Term::Lend(kind, cell) => cells::lend_value_type(kernel, cx, kind, cell, at),
        Term::Read(cell) => cells::read_type(kernel, cx, cell, at),
        Term::Write(cell, value) => cells::write_type(kernel, cx, cell, value, at),
        Term::Val(pointer) => cells::val_type(kernel, cx, pointer, at),
        Term::Place(cell) => cells::place_term_type(kernel, cx, cell, at),
        Term::List(elem, items) => {
            let items = store.terms(items).to_vec();
            cells::list_type(kernel, cx, elem, &items, at)
        }
        Term::Repeat(elem, item, count) => cells::repeat_type(kernel, cx, elem, item, count, at),
        Term::Const(written, form) => const_type(kernel, cx, written, form, at),
        Term::Var(ix) => match cx.at_index(ix) {
            Some(local) => Ok(local.ty.clone()),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id) => {
            ending::mention_in(kernel, cx, id, at)?;
            global_type(kernel, id, at)
        }
        Term::TypeCon(id) => type_con_type(kernel, id, at),
        Term::Ctor(id) => ctor_type(kernel, id, at),
        Term::Meta(_) => Err(kernel.refuse(at, Why::Meta)),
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
            if class == PiClass::Runs && !has_mut_binder(kernel, telescope, at)? {
                return Err(kernel.refuse(at, Why::Class));
            }
            let (inner, mut levels) = open_telescope(kernel, cx, telescope, Kind::Runs, at)?;
            let inner = held_by_kind(kernel, cx, &inner, term)?;
            levels.push((is_type(kernel, &inner.erased(), body)?, place(kernel, body)));
            if class == PiClass::Zero {
                zero_function(kernel, cx, &inner, term, telescope, at)?;
            }
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Lam(telescope, body) => lam_type(kernel, cx, telescope, body, at),
        Term::App(fun, args) => app_type(kernel, cx, fun, args, at),
        Term::Let(id) => let_type(kernel, cx, id, at),
        Term::TupleTy(telescope, written) => {
            // The only class a mark may state on a tuple type is `0`
            // (`lang.md` 2.13).
            if written.is_some_and(|class| class != Class::Zero) {
                return Err(kernel.refuse(at, Why::Class));
            }
            // The self name binds nothing in the core: a field that names an
            // earlier one through it is that field's variable (`lang.md`
            // 2.13), so the telescope is an ordinary one.
            let (_, levels) = open_telescope(kernel, cx, telescope, Kind::Runs, at)?;
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Tuple(ty, fields) => tuple_type(kernel, cx, ty, fields, at),
        Term::Proj(base, field, _) => proj_type(kernel, cx, base, field, at),
        Term::Match(id) => match_type(kernel, cx, id, at),
        Term::Fix(id) => fix_type(kernel, cx, id, at),
        Term::Nat(_) => match kernel.signature.builtins().nat {
            Some(nat) => Ok(Value::new(ValueKind::TypeCon(nat, Vec::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        // The kernel has no rule yet for a literal of an integer type that
        // is not `u64` (`lang.md` 2.11).
        Term::Integer(..) => Err(kernel.refuse(at, Why::NotBuilt)),
        Term::U64(_) => match kernel.signature.builtins().u64_type {
            Some(machine) => Ok(Value::new(ValueKind::Global(machine, Vec::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        // A string literal is the address of its bytes, a `Ref(Str)`
        // (`lang.md` 2.11). Where the library declares no `Ref`, it is a
        // reader of static data, `Ref Const Str` (4.6).
        Term::Str(_) => {
            let builtins = kernel.signature.builtins();
            let Some(text) = builtins.str_type else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let text = Value::new(ValueKind::Global(text, Vec::new()));
            Ok(match builtins.ref_type {
                Some(reference) => {
                    Value::new(ValueKind::Global(reference, vec![Elim::App(vec![text])]))
                }
                None => Value::new(ValueKind::Ref(text, PlaceValue::Static)),
            })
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
pub fn check(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    check_in(kernel, cx, term, expected, false)
}

/// [`check`], where `binding` says that `term` is the value of a binding:
/// the one place the cell of a local stands (`lang.md` 2.10).
fn check_in(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
    binding: bool,
) -> Result<(), Refusal> {
    // In an erased position an array is the list of the contents of its
    // cells (`lang.md` 2.10).
    if cells::array_content(kernel, cx, term, expected)? {
        return Ok(());
    }
    if cells::content_list(kernel, cx, term, expected)? {
        return Ok(());
    }
    if cells::array_value(kernel, cx, term, expected)? {
        return Ok(());
    }
    // A built-in form that gives a tuple of tokens, or the address of a
    // field, is read against the type its place states.
    if forms::checked(kernel, cx, term, expected, binding)? {
        return Ok(());
    }
    let asked = ask_sorts(kernel, cx.depth(), term, expected)?;
    let checked = check_asked(kernel, cx, term, expected);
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
fn ask_sorts(
    kernel: &mut Kernel,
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
fn under_bindings(kernel: &Kernel, term: TermId) -> (TermId, u32) {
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
fn check_asked(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    let found = match written_function(kernel, term) {
        true => {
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
            type_of(kernel, &cx.opening(kind), term)?
        }
        false => type_of(kernel, cx, term)?,
    };
    let found = function_class(kernel, term, found, expected)?;
    let at = place(kernel, term);
    if !fits(kernel, cx.depth(), &found, expected, at)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    class_fits(kernel, cx, term, expected)
}

/// Checks the class of a type given where a sort with a class is expected
/// (`lang.md` 1.3, rule 2; 1.4): `term`, already of type `expected`, is of
/// class `c` when `c Type` is expected. A function written in place is
/// checked so on its body, against the result the expected function type
/// asks for: a lambda whose expected result is `0 Type` gives a type of class
/// `0`. Conversion compares sorts by level alone, so this is the only place
/// the class is read.
fn class_fits(
    kernel: &mut Kernel,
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

fn class_fits_step(
    kernel: &mut Kernel,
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
                let itself = Value::new(ValueKind::Pi(
                    own.clone(),
                    Closure::Term {
                        env: cx.env().clone(),
                        term: data.result,
                    },
                    PiClass::Computed,
                ));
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
fn written_function(kernel: &Kernel, term: TermId) -> bool {
    match kernel.store.term(term) {
        Some(Term::Lam(..)) => true,
        Some(Term::Fix(id)) => {
            kernel.store.fix_data(id).map(|data| data.kind) == Some(FixKind::Function)
        }
        _ => false,
    }
}

/// What `0 function` asks of the function type `term` of `cx`, whose binders
/// are those of `telescope` and stand in `inner` (`lang.md` 1.2). The mark
/// says nothing on a function that its result erases already. An erased
/// function holds every binder at `0`, so a binder of a type known to be used
/// once writes its `0`: with nothing written the function
/// would seem to take what it only mentions. While the signature says that
/// only tokens act, a `0 function` still moves what it takes, and neither is
/// asked: both speak of the function that holds every binder at `0`.
fn zero_function(
    kernel: &mut Kernel,
    cx: &Context,
    inner: &Context,
    term: TermId,
    telescope: TelescopeId,
    at: Origin,
) -> Result<(), Refusal> {
    if !kernel.signature.resources_act() {
        return Ok(());
    }
    let ty = eval(kernel, cx.env(), term)?;
    if class::erased_unwritten(kernel, cx, &ty)? {
        return Err(kernel.refuse(at, Why::Class));
    }
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    for (binder, level) in list.iter().zip(cx.depth().0..) {
        if binder.written != Written::None {
            continue;
        }
        let Some(binder_ty) = inner.at_level(Lvl(level)).map(|local| local.ty.clone()) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        let class = class::class_of(kernel, inner, &binder_ty)?;
        if class::acts(kernel, class) {
            return Err(kernel.refuse_at(binder.ty, Why::Class));
        }
    }
    Ok(())
}

/// The context `inner`, which stands under the binders of the function type
/// `term` of `cx`, with each binder standing to the rule of closed terms as
/// the kind of the function type holds it (`lang.md` 1.2): every binder of an
/// erased function is held at `0`, and so is a binder of a tracked function
/// declared `*`. A binder held at `0` is closed, so a call through it is a
/// term (rule 6 of 1.3). Only the rules that speak of a function value that
/// is not known read it, so while the signature leaves those off nothing is
/// asked.
fn held_by_kind(
    kernel: &mut Kernel,
    cx: &Context,
    inner: &Context,
    term: TermId,
) -> Result<Context, Refusal> {
    if !kernel.signature.resources_act() {
        return Ok(inner.clone());
    }
    // The result of the type is not typed yet. A type that cannot be read is
    // refused where its result is typed, so here it only counts as one that
    // runs.
    let kind = eval(kernel, cx.env(), term)
        .and_then(|ty| class::kind_of_function(kernel, cx, &ty))
        .unwrap_or(None);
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
/// takes the class from its result, and `0 function` or a function type
/// that runs is said where it is expected (`lang.md` 2.5). Any other type
/// comes back as it is.
fn function_class(
    kernel: &mut Kernel,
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

/// True when a binder of the telescope lends a cell to write (`lang.md`
/// 2.5), which is what a function type said to run needs: its type is a
/// `Mut`.
fn has_mut_binder(kernel: &Kernel, telescope: TelescopeId, at: Origin) -> Result<bool, Refusal> {
    match kernel.store.telescope(telescope) {
        Some(list) => Ok(list
            .iter()
            .any(|binder| matches!(kernel.store.term(binder.ty), Some(Term::Mut(..))))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when a value of type `found` may stand where `expected` is asked for.
fn fits(
    kernel: &mut Kernel,
    depth: Lvl,
    found: &Value,
    expected: &Value,
    at: Origin,
) -> Result<bool, Refusal> {
    let found = whnf(kernel, found)?;
    let expected = whnf(kernel, expected)?;
    if let (ValueKind::Sort(lower, _), ValueKind::Sort(upper, _)) = (found.kind(), expected.kind())
    {
        if lower != upper {
            kernel.levels.at_most(*lower, *upper, kernel.global, at);
        }
        return Ok(true);
    }
    kernel.cache.place = at;
    crate::conv::conv(kernel, depth, &found, &expected)
}

/// The level of `term` as a type: its type is a `Sort` (`Why::Mismatch`
/// else).
pub(crate) fn is_type(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Level, Refusal> {
    let ty = type_of(kernel, cx, term)?;
    match whnf(kernel, &ty)?.kind() {
        ValueKind::Sort(level, _) => Ok(*level),
        _ => Err(kernel.refuse_at(term, Why::Mismatch)),
    }
}

/// `Type` at a level of its own, at least each of `levels`: the least upper
/// bound, as the level graph states it (`lang.md` 1.4).
fn sort_above(kernel: &mut Kernel, levels: &[(Level, Origin)], at: Origin) -> Value {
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
/// binder at `0`, and a tracked one those declared `*`, and a binder held at
/// `0` is no runtime variable.
fn open_telescope(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: TelescopeId,
    kind: Kind,
    at: Origin,
) -> Result<(Context, Vec<(Level, Origin)>), Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = list.to_vec();
    let mut inner = cx.clone();
    let mut levels = Vec::with_capacity(list.len());
    for binder in list {
        let level = is_type(kernel, &inner.erased(), binder.ty)?;
        levels.push((level, place(kernel, binder.ty)));
        let ty = eval(kernel, inner.env(), binder.ty)?;
        class::check_written(
            kernel,
            &inner,
            binder.written,
            &ty,
            place(kernel, binder.ty),
        )?;
        // A key and a ghost are no runtime variables (`lang.md` 2.15).
        let held_at_zero = match kind {
            Kind::Runs => false,
            Kind::Erased => true,
            Kind::Tracked => class::counting(kernel, &inner, binder.written, &ty)? == Class::Many,
        };
        let closedness = if binder.key {
            Closedness::Key
        } else if binder.written == Written::Ghost || held_at_zero {
            Closedness::Closed
        } else {
            Closedness::ByType
        };
        let local = Local {
            ty,
            definition: None,
        };
        inner = cells::push_binder(
            kernel,
            &inner,
            local,
            closedness,
            binder.twin_of,
            place(kernel, binder.ty),
        )?;
    }
    Ok((inner, levels))
}

// ---- the rules ------------------------------------------------------------------

/// A global's declared type, evaluated closed. A definition with no body yet
/// is `Why::NoBody`; an `extern` and an `axiom` have none by nature.
fn global_type(kernel: &mut Kernel, id: GlobalId, at: Origin) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if decl.kind == GlobalKind::Def && decl.body.is_none() {
        return Err(kernel.refuse(at, Why::NoBody));
    }
    eval(kernel, &Env::new(), decl.ty)
}

/// The `Pi` of a type former's parameters and indices to `Type` at its level,
/// or that `Type` itself when it takes nothing.
fn type_con_type(kernel: &mut Kernel, id: TypeConId, at: Origin) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let (params, indices, level) = (decl.params, decl.indices, decl.level);
    let count = kernel.store.telescope_len(params) + kernel.store.telescope_len(indices);
    let sort = Value::new(ValueKind::Sort(
        kernel.levels.of_core(level),
        SortClass::Any,
    ));
    if count == 0 {
        return Ok(sort);
    }
    let first = kernel.cache.placeholders(count);
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env: Env::new(),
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
fn ctor_type(kernel: &mut Kernel, id: CtorId, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let params = store.telescope_len(owner.params);
    let owner_params = owner.params;
    let count = params + store.telescope_len(decl.fields);
    let first = eval::placeholders(kernel, count, at)?;
    let vars: Vec<Value> = (0..count)
        .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
        .collect();
    let env = Env::new().extend(&vars);
    let mut args: Vec<Value> = vars.iter().take(params as usize).cloned().collect();
    for &index in store.terms(decl.result_indices) {
        args.push(eval(kernel, &env, index)?);
    }
    let result = Value::new(ValueKind::TypeCon(decl.type_con, args));
    if count == 0 {
        return Ok(result);
    }
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env: Env::new(),
            id: owner_params,
            rest: Some(decl.fields),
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

/// A function: its binders are types, its body is typed under them, and its
/// type is the `Pi` of the binders to the type of the body.
///
/// The type of the body is a value under the binders, and the kernel makes no
/// term, so the `Pi` holds that value with each binder's variable renamed to
/// one of the closure's own.
fn lam_type(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: TelescopeId,
    body: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let kind = cx.opens.unwrap_or(Kind::Runs);
    let cx = &cx.opening(None);
    let (inner, _) = open_telescope(kernel, cx, telescope, kind, at)?;
    let inner = match kind {
        Kind::Tracked => inner.tracked_function(),
        Kind::Runs | Kind::Erased => inner,
    };
    let body_ty = type_of(kernel, &inner, body)?;
    let base = cx.depth().0;
    let count = inner.depth().0.saturating_sub(base);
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
    Ok(Value::new(ValueKind::Pi(
        Telescope::of_term(cx.env().clone(), telescope),
        Closure::Value {
            first,
            count,
            value,
        },
        PiClass::Computed,
    )))
}

/// A call: the type of the head is a `Pi` of exactly as many binders as there
/// are arguments (`Why::Arity` else), each argument checks against its
/// binder's type with the earlier arguments in it, and the type is the result
/// at the arguments.
///
/// Each argument stands in the position its binder is held at (`lang.md` 1.1,
/// 1.2): a tracked function holds its binders as the fields of a value held
/// `tracked` are, and an erased one holds every binder at `0`. A constructor
/// takes each field at the class it is held at where the value is built
/// (2.4). A call that is no term is refused in an erased position, and a call
/// of what runs in the body of a tracked function, which emits no code (rule
/// 6 of 1.3, 2.5).
fn app_type(
    kernel: &mut Kernel,
    cx: &Context,
    fun: TermId,
    args: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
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
    let fun_ty = match hole {
        Some(id) => decided_goal(kernel, id, place(kernel, fun))?,
        None => type_of(kernel, cx, fun)?,
    };
    let fun_ty = whnf(kernel, &fun_ty)?;
    let ValueKind::Pi(telescope, closure, _) = fun_ty.kind() else {
        return Err(kernel.refuse(at, Why::Arity));
    };
    let list = binders(kernel, telescope, at)?;
    let args = store.terms(args);
    if list.len() != args.len() {
        return Err(kernel.refuse(at, Why::Arity));
    }
    let callee = match store.term(fun) {
        Some(Term::Ctor(_)) => Callee::Builds,
        Some(Term::TypeCon(_) | Term::Decided(_)) => Callee::Other,
        _ => Callee::Function,
    };
    // The kind of the function called. A tracked one is written so. Whether
    // any other is erased or runs is read off its whole type, and only where
    // a rule asks: while the signature says that only tokens act, a `0
    // function` still takes each argument at the class of its binder, and
    // only a tracked function has to call nothing that runs.
    let counted = cx.position() != Position::Erased;
    let kind = match (callee, fun_ty.kind()) {
        (Callee::Function, ValueKind::Pi(_, _, PiClass::Tracked)) => Some(Kind::Tracked),
        (Callee::Function, _)
            if kernel.signature.resources_act() || (counted && cx.in_tracked_function()) =>
        {
            class::kind_of_function(kernel, cx, &fun_ty)?
        }
        _ => None,
    };
    let holder = match kind {
        Some(Kind::Tracked) => cx.under(Class::Tracked),
        Some(Kind::Erased) if kernel.signature.resources_act() => cx.erased(),
        _ => cx.clone(),
    };
    let mut values = Vec::with_capacity(args.len());
    for (binder, &arg) in list.iter().zip(args) {
        let expected = binder_type(kernel, telescope, binder, &values)?;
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
        let arg_cx = holder.under(class);
        check(kernel, &arg_cx, arg, &expected)?;
        // What a key is given in code that runs is closed, and computed as
        // `const` is: a value form, or a `const` that carries one
        // (`lang.md` 2.3, 2.15). A token has no value form, so it is never
        // given to a key of class `1`. In a type or a proof every variable
        // counts `0`, and `const` is not looked at there.
        if binder.key && cx.position() == Position::Runtime {
            if !is_closed(kernel, cx, arg)? {
                return Err(kernel.refuse_at(arg, Why::Key));
            }
            if !is_value_form(kernel, cx, arg, Forms::Key)? && !is_over_keys(kernel, cx, arg)? {
                return Err(kernel.refuse_at(arg, Why::Const));
            }
        }
        values.push(action::value_of(kernel, &arg_cx, arg)?);
    }
    if let Some(id) = hole {
        arith::check_evidence_at(kernel, cx, id, &values, place(kernel, fun))?;
    }
    if callee == Callee::Function {
        // A tracked function emits no code. A call in its body of a
        // function that runs is a term, as it is in a type, when the
        // function is no action: nothing of it is in the program. A call
        // of an action that runs is code, which stands nowhere there (rule
        // 6 of `lang.md` 1.3).
        let in_code = counted && !(kind == Some(Kind::Runs) && cx.in_tracked_function());
        if !in_code && !action::is_term(kernel, cx, fun, args)? {
            return Err(kernel.refuse(at, Why::Action));
        }
    }
    eval::open_call(kernel, telescope, closure, &values, at)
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

/// The proof an equation of a machine extern gives, applied to `args`
/// (`lang.md` 2.15). Each argument is a `u64` whose value is a literal, and
/// the kernel decides the equation at the two literals itself: the type is
/// the one the equation gives there, read off the extern's own result type,
/// never off the goal the hole carries. Literals that do not satisfy the
/// equation, or an argument that is no literal, are `Why::Evidence`.
fn equation_proof_type(
    kernel: &mut Kernel,
    cx: &Context,
    hole: eval::Hole,
    args: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(word) = kernel.signature.builtins().u64_type else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let word = Value::new(ValueKind::Global(word, Vec::new()));
    let &[a, b] = kernel.store.terms(args) else {
        return Err(kernel.refuse(at, Why::Arity));
    };
    // A proof stands in an erased position, and so do its arguments.
    let erased = cx.erased();
    let mut literals = [0u64; 2];
    for (slot, arg) in literals.iter_mut().zip([a, b]) {
        check(kernel, &erased, arg, &word)?;
        let value = eval(kernel, cx.env(), arg)?;
        match whnf(kernel, &value)?.kind() {
            ValueKind::U64(number) => *slot = *number,
            _ => return Err(kernel.refuse_at(arg, Why::Evidence)),
        }
    }
    let [a, b] = literals;
    match eval::hole_type(kernel, hole, a, b)? {
        Some(ty) => Ok(ty),
        None => Err(kernel.refuse(at, Why::Evidence)),
    }
}

/// A `let`: its type is a type that fits what is written at its head, its
/// value checks against it, and the body is typed with the binder defined to
/// the value. The type of the body cannot mention the binder, since the
/// binder always stands for its value. The value stands in an erased
/// position when the binding is of class `0` (`lang.md` 1.2).
fn let_type(kernel: &mut Kernel, cx: &Context, id: LetId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.let_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    is_type(kernel, &cx.erased(), data.ty)?;
    let ty = eval(kernel, cx.env(), data.ty)?;
    class::check_written(kernel, cx, data.written, &ty, place(kernel, data.ty))?;
    if data.written != Written::Ghost && action::is_action_call(kernel, cx, data.value)? {
        kernel.code_bindings.insert(id);
    }
    let class = binding_scale(kernel, cx, data.written, &ty, data.value)?;
    let value_cx = cx.under(class);
    check_in(kernel, &value_cx, data.value, &ty, true)?;
    // The frame mark of a cell is taken by the end of that cell alone, in
    // the body of the binding (`lang.md` 2.10).
    if matches!(forms::form_of(kernel, data.value), Some(Form::Cell(_))) {
        forms::frame_mark_ends(kernel, data.body)?;
    }
    let value = action::value_of(kernel, &value_cx, data.value)?;
    let local = Local {
        ty,
        definition: Some(value),
    };
    // A binding is transparent, so a name bound to a closed term is closed
    // (`lang.md` 2.7, 2.15).
    let inner = cells::push_binder(
        kernel,
        cx,
        local,
        Closedness::As(data.value, cx.depth()),
        data.twin_of,
        at,
    )?;
    type_of(kernel, &inner, data.body)
}

/// The scale the value of a binding is counted at (`lang.md` 2.7). The value
/// runs once and is counted once, and its result belongs to the binder, used
/// at the binder's class. A variable, a path, a lambda or a local function
/// as the value is no computation: it flows into the binder, and is counted
/// at the binder's class. A binding of class `0` does not run, so its value
/// stands in an erased position, unless the value may not end or is a call
/// that writes a cell: such a binding runs where it is written whatever its
/// class (1.2, 2.5, 2.8). So does a binding with nothing written whose value
/// is a call that is no term: the call stands in code whatever the class of
/// what it gives, as `pinned = memory.freeze(at = table);` does (rule 6 of
/// 1.3). Written `0`, the binding is erased, and the call is refused there.
pub fn binding_scale(
    kernel: &mut Kernel,
    cx: &Context,
    written: lus_core::term::Written,
    ty: &Value,
    value: TermId,
) -> Result<Class, Refusal> {
    let tracked = cx.position() == Position::Tracked;
    binding_scale_in(kernel, cx, tracked, None, written, ty, value)
}

/// The scale of [`binding_scale`], for a binding that stands in a tracked
/// position when `tracked` says so: nothing is in the program there, so a
/// binder declared `*` is held at `0` (`lang.md` 2.4). `in_code` says whether
/// the value is a call that is no term, when the caller knows it.
pub fn binding_scale_in(
    kernel: &mut Kernel,
    cx: &Context,
    tracked: bool,
    in_code: Option<bool>,
    written: lus_core::term::Written,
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
                None => action::is_action_call(kernel, cx, value)?,
            };
        return Ok(
            if in_code || may_not_end(kernel, value) || writes(kernel, cx, value)? {
                Class::One
            } else {
                Class::Zero
            },
        );
    }
    Ok(if flows_in(kernel, value) {
        class
    } else {
        Class::One
    })
}

/// True when the value of a binding flows into the binder as it is: a
/// variable, a path of one, a lambda or a local function (`lang.md` 2.7).
fn flows_in(kernel: &Kernel, value: TermId) -> bool {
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

/// True when a term is a call of a function that lends a cell to write: it
/// runs whatever the class of its result, even when the result is only a
/// fact about what it wrote (`lang.md` 2.5).
pub(crate) fn writes(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<bool, Refusal> {
    let Some(Term::App(head, _)) = kernel.store.term(term) else {
        return Ok(false);
    };
    if matches!(
        kernel.store.term(head),
        Some(Term::TypeCon(_) | Term::Ctor(_) | Term::Decided(_))
    ) {
        return Ok(false);
    }
    let ty = type_of(kernel, &cx.erased(), head)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, _, class) = ty.kind() else {
        return Ok(false);
    };
    match class {
        // A tracked function emits no code, so it writes no cell.
        PiClass::Zero | PiClass::Tracked => Ok(false),
        PiClass::Runs => Ok(true),
        PiClass::Computed => lends_to_write(kernel, telescope),
    }
}

/// True when a binder of a telescope is a writer, a `Mut`, by its type
/// under fresh variables for the binders before it (`lang.md` 2.5).
pub(crate) fn lends_to_write(kernel: &mut Kernel, telescope: &Telescope) -> Result<bool, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut vars = Vec::with_capacity(list.len());
    let count =
        u32::try_from(list.len()).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
    let base = eval::placeholders(kernel, count, Origin::CHECKER)?;
    for (at, binder) in (0u32..).zip(&list) {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        if matches!(whnf(kernel, &ty)?.kind(), ValueKind::Mut(..)) {
            return Ok(true);
        }
        vars.push(Value::var(Lvl(base.0.saturating_add(at))));
    }
    Ok(false)
}

/// True when a term holds an `unbounded` loop or mentions a definition that
/// may not end (`lang.md` 2.8: a mention is enough). A term the store does
/// not hold counts as one that may not end.
pub(crate) fn may_not_end(kernel: &Kernel, term: TermId) -> bool {
    let store = kernel.store;
    let table = &kernel.info.may_not_end;
    let mut todo = vec![term];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return true;
        };
        match node {
            Term::Global(id) if table.get(id.index() as usize) == Some(&true) => return true,
            Term::Fix(id)
                if store.fix_data(id).map(|data| data.unfold) != Some(Unfold::Transparent) =>
            {
                return true;
            }
            _ => {}
        }
        match ending::parts(store, kernel.signature, node) {
            Some(parts) => todo.extend(parts.iter().map(|part| part.term)),
            None => return true,
        }
    }
    false
}

/// True when `term`, in `cx`, is closed: it mentions no runtime variable
/// (`lang.md` 2.15). A local of class `0`, a key, a ghost, and the name of a
/// local function are none; a binding is closed when its value is, and a name
/// a pattern binds when its scrutinee is. The parts of a decided hole are
/// closed on their own. A term the store does not hold is not closed.
pub fn is_closed(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    // Each entry is a term, how many locals of `cx` it stands among, and how
    // many binders of its own are around it. The walk keeps its own list, so
    // a deep term costs no stack.
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut read: std::collections::BTreeSet<Lvl> = std::collections::BTreeSet::new();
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
                Closedness::Closed | Closedness::Key => {}
                Closedness::As(value, below) => todo.push((value, below, 0)),
                Closedness::ByType => {
                    let Some(local) = cx.at_level(lvl) else {
                        return Err(kernel.refuse_at(at, Why::Malformed));
                    };
                    let ty = local.ty.clone();
                    if class::class_of(kernel, cx, &ty)? != class::Class4::Zero {
                        return Ok(false);
                    }
                }
            }
            continue;
        }
        // A decided hole is applied to the variables of its scope by
        // construction, and what it proves is closed on its own.
        if let Term::App(head, _) = node
            && matches!(store.term(head), Some(Term::Decided(_)))
        {
            continue;
        }
        let Some(parts) = ending::parts(store, signature, node) else {
            return Ok(false);
        };
        for part in parts {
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
fn is_over_keys(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let mut todo: Vec<(TermId, Lvl, u32)> = vec![(term, cx.depth(), 0)];
    let mut read: std::collections::BTreeSet<Lvl> = std::collections::BTreeSet::new();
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
                Closedness::Closed | Closedness::ByType => {}
            }
            continue;
        }
        if let Term::App(head, _) = node
            && matches!(store.term(head), Some(Term::Decided(_)))
        {
            continue;
        }
        let Some(parts) = ending::parts(store, signature, node) else {
            return Ok(false);
        };
        for part in parts {
            if part.edge != ending::Edge::Closed {
                todo.push((part.term, depth, under.saturating_add(part.under)));
            }
        }
    }
    Ok(false)
}

/// A `const` (`lang.md` 2.15): the term, typed in an erased position since it
/// never runs, is closed; the value form has the type of the term and is a
/// value form; and the strict evaluator computes the value form from the
/// term. A term that is not closed, that is stuck or that computes to
/// another value is `Why::Const`, and one cut short `Why::Limit`. The type
/// is the type of the term.
fn const_type(
    kernel: &mut Kernel,
    cx: &Context,
    written: TermId,
    form: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let ty = type_of(kernel, &cx.erased(), written)?;
    check(kernel, cx, form, &ty)?;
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

/// What a value form may hold besides literals, strings, constructors and
/// tuples of value forms, functions and types (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Forms {
    /// The value form a `const` carries: nothing else.
    Written,
    /// What a key is given at a call: also a key of the context, which is a
    /// value form at each instance, a name bound to such a term, and a
    /// `const`, which carries one.
    Key,
}

/// True when `term`, in `cx`, is a value form (`lang.md` 2.15): a literal, a
/// string, a constructor or a tuple whose runtime parts are value forms, a
/// function (a lambda, a local function), a global, or a type; and what
/// `forms` adds. An erased part is not looked at: a value form drops it. A
/// term the store does not hold is none.
pub fn is_value_form(
    kernel: &mut Kernel,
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
        match node {
            Term::U64(_)
            | Term::Nat(_)
            | Term::Str(_)
            | Term::Lam(..)
            | Term::Global(_)
            | Term::Ctor(_)
            | Term::TypeCon(_)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..) => {}
            // `m/n` where a `Part` is expected is one literal (`lang.md`
            // 2.11).
            Term::Form(id) if matches!(store.form(id), Some(Form::Part(..))) => {}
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
                    Closedness::Closed | Closedness::ByType => return Ok(false),
                }
            }
            Term::App(head, args) => {
                let args = store.terms(args);
                match store.term(head) {
                    // A type former applied is a type.
                    Some(Term::TypeCon(_)) => {}
                    Some(Term::Ctor(ctor)) => {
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
fn ctor_telescope(kernel: &Kernel, ctor: CtorId) -> Option<Telescope> {
    let decl = kernel.signature.ctor(ctor)?;
    let owner = kernel.signature.type_con(decl.type_con)?;
    Some(Telescope {
        env: Env::new(),
        id: owner.params,
        rest: Some(decl.fields),
        implicit_first: true,
        made: None,
    })
}

/// The environment of the first `depth` locals of `cx`: the one a term that
/// stands among them evaluates in.
fn env_below(cx: &Context, depth: Lvl) -> Env {
    let mut env = cx.env().clone();
    let mut extra = cx.depth().0.saturating_sub(depth.0);
    while extra > 0 {
        let Some((_, rest)) = env.split() else {
            break;
        };
        let rest = rest.clone();
        env = rest;
        extra -= 1;
    }
    env
}

/// The arguments of `args`, given in `env` to the binders of `telescope`,
/// whose binder runs: it is not written `0` and its type is not of class `0`
/// (`lang.md` 1.1). A list of the wrong length is `Why::Arity`.
fn runtime_parts(
    kernel: &mut Kernel,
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
/// binder's type with the earlier fields in it. An earlier field that is a
/// local stands for that local's cell as well as its value, so `(q, ref
/// q.deref)` is a `(p: Ptr(u64), r: Ref(u64, p.deref))` (`lang.md` 2.10,
/// 4.6).
fn tuple_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: TermId,
    fields: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    is_type(kernel, &cx.erased(), ty)?;
    let tuple_ty = whnf_term(kernel, cx.env(), ty)?;
    let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
        return Err(kernel.refuse_at(ty, Why::Mismatch));
    };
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
        check(kernel, &field_cx, field, &expected)?;
        let value = action::value_of(kernel, &field_cx, field)?;
        let local = match store.term(field) {
            Some(Term::Var(ix)) if binder.twin_of.is_none() => {
                Lvl::of_index(Lvl(cx.env().len()), ix)
            }
            _ => None,
        };
        env = match local {
            Some(local) => env.push_cell_of(value, local),
            None => eval::bind_binder(kernel, &env, value, binder, at)?,
        };
    }
    Ok(tuple_ty)
}

/// A projection: the field of a tuple or of a record, at the projections of
/// the earlier fields; or the field in memory of an address or a permission
/// (`lang.md` 2.10). A field past the end, or a base that has no fields, is
/// `Why::Malformed`.
fn proj_type(
    kernel: &mut Kernel,
    cx: &Context,
    base: TermId,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let base_ty = type_of(kernel, cx, base)?;
    let base_ty = whnf(kernel, &base_ty)?;
    let base_value = eval(kernel, cx.env(), base)?;
    let builtins = *kernel.signature.builtins();
    let earlier = |kernel: &mut Kernel| -> Result<Vec<Value>, Refusal> {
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
        ValueKind::TypeCon(id, args) => {
            let (fields, env) = record_fields(kernel, *id, args, at)?;
            let Some(binder) = fields.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let earlier = earlier(kernel)?;
            eval(kernel, &env.extend(&earlier), binder.ty)
        }
        ValueKind::Global(id, spine) if Some(*id) == builtins.ptr => {
            let [Elim::App(args)] = spine.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let [record] = args.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let field_ty = memory_field(kernel, cx, record, field, at)?;
            Ok(Value::new(ValueKind::Global(
                *id,
                vec![Elim::App(vec![field_ty])],
            )))
        }
        _ => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The fields of a record type at its parameters, and the environment the
/// field types stand in (the parameters). A record is a type with exactly one
/// constructor that refines no index (`lang.md` 2.10); anything else is
/// `Why::Malformed`.
fn record_fields(
    kernel: &mut Kernel,
    id: TypeConId,
    args: &[Value],
    at: Origin,
) -> Result<(Vec<Binder>, Env), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let found = signature.type_con(id).and_then(|decl| {
        let [only] = decl.ctors.as_slice() else {
            return None;
        };
        let ctor = signature.ctor(*only)?;
        let params = store.telescope_len(decl.params) as usize;
        let fields = store.telescope(ctor.fields)?;
        let plain = ctor.result_indices.is_empty() && args.len() == params;
        plain.then(|| fields.to_vec())
    });
    match found {
        Some(fields) => Ok((fields, Env::new().extend(args))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The type of field `field` of the record `record` in memory, when that
/// field has a path (`lang.md` 2.10): its class is not `0`, its type
/// mentions no earlier field, and its type has a size. Anything else is
/// `Why::Malformed`.
fn memory_field(
    kernel: &mut Kernel,
    cx: &Context,
    record: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let record = whnf(kernel, record)?;
    let (fields, env) = match record.kind() {
        ValueKind::TupleTy(telescope, _) => {
            (binders(kernel, telescope, at)?, telescope.env.clone())
        }
        ValueKind::TypeCon(id, args) => record_fields(kernel, *id, args, at)?,
        _ => return Err(kernel.refuse(at, Why::Malformed)),
    };
    let Some(binder) = fields.get(field as usize) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if mentions(kernel, binder.ty, field, 0)? {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    // The type mentions no earlier field, so what stands for them is never
    // read; the closure variables keep that true of any value it could meet.
    let first = kernel.cache.placeholders(field);
    let unread: Vec<Value> = (0..field)
        .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
        .collect();
    let ty = eval(kernel, &env.extend(&unread), binder.ty)?;
    if size::is_erased(kernel, cx, binder, &ty)? || size::no_size(kernel, cx, &ty, &[])? {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    Ok(ty)
}

/// True when `term`, read under `depth` binders of its own, mentions one of
/// the `count` variables just outside them. A term the store does not hold
/// counts as mentioning them.
fn mentions(kernel: &mut Kernel, term: TermId, count: u32, depth: u32) -> Result<bool, Refusal> {
    if count == 0 {
        return Ok(false);
    }
    enter(kernel, Origin::CHECKER)?;
    let found = mentions_term(kernel, term, count, depth);
    leave(kernel);
    found
}

fn mentions_term(
    kernel: &mut Kernel,
    term: TermId,
    count: u32,
    depth: u32,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(node) = store.term(term) else {
        return Ok(true);
    };
    let deeper = |by: u32| depth.saturating_add(by);
    let telescope = |kernel: &mut Kernel, id: TelescopeId| -> Result<Option<u32>, Refusal> {
        let Some(list) = store.telescope(id) else {
            return Ok(None);
        };
        for (at, binder) in list.iter().enumerate() {
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            if mentions(kernel, binder.ty, count, deeper(at))? {
                return Ok(None);
            }
            if let Some(cell) = binder.twin_of
                && mentions_place_node(kernel, cell, count, deeper(at))?
            {
                return Ok(None);
            }
        }
        Ok(Some(u32::try_from(list.len()).unwrap_or(u32::MAX)))
    };
    let found = match node {
        Term::Form(_) => match store.flat_parts(node) {
            Some(parts) => any(kernel, &parts, count, depth)?,
            None => true,
        },
        Term::Array(elem, len) => {
            mentions(kernel, elem, count, depth)? || mentions(kernel, len, count, depth)?
        }
        Term::Ref(ty, cell) | Term::Mut(ty, cell) => {
            mentions(kernel, ty, count, depth)? || mentions_place(kernel, cell, count, depth)?
        }
        Term::Lend(_, cell) | Term::Read(cell) | Term::Val(cell) | Term::Place(cell) => {
            mentions_place(kernel, cell, count, depth)?
        }
        Term::Write(cell, value) => {
            mentions_place(kernel, cell, count, depth)? || mentions(kernel, value, count, depth)?
        }
        Term::List(elem, items) => {
            mentions(kernel, elem, count, depth)? || any(kernel, store.terms(items), count, depth)?
        }
        Term::Repeat(elem, item, times) => {
            mentions(kernel, elem, count, depth)?
                || mentions(kernel, item, count, depth)?
                || mentions(kernel, times, count, depth)?
        }
        Term::Const(written, form) => {
            mentions(kernel, written, count, depth)? || mentions(kernel, form, count, depth)?
        }
        Term::Var(ix) => ix.0 >= depth && ix.0 - depth < count,
        Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_) => false,
        // The goal and the hypotheses of a decided hole are closed.
        Term::Decided(_) => false,
        Term::Pi(id, body, _) | Term::Lam(id, body) => match telescope(kernel, id)? {
            None => true,
            Some(len) => mentions(kernel, body, count, deeper(len))?,
        },
        Term::TupleTy(id, _) => telescope(kernel, id)?.is_none(),
        Term::App(fun, args) => {
            mentions(kernel, fun, count, depth)? || any(kernel, store.terms(args), count, depth)?
        }
        Term::Let(id) => match store.let_data(id) {
            None => true,
            Some(data) => {
                let twin = match data.twin_of {
                    Some(cell) => mentions_place_node(kernel, cell, count, depth)?,
                    None => false,
                };
                twin || mentions(kernel, data.ty, count, depth)?
                    || mentions(kernel, data.value, count, depth)?
                    || mentions(kernel, data.body, count, deeper(1))?
            }
        },
        Term::Tuple(ty, fields) => {
            mentions(kernel, ty, count, depth)? || any(kernel, store.terms(fields), count, depth)?
        }
        Term::Proj(base, ..) => mentions(kernel, base, count, depth)?,
        Term::Match(id) => match store.match_data(id) {
            None => true,
            Some(data) => {
                let mut found = mentions(kernel, data.scrutinee, count, depth)?
                    || mentions(kernel, data.motive, count, deeper(1))?;
                for branch in store.branches(data.branches) {
                    if found {
                        break;
                    }
                    let bound = match branch.ctor {
                        Some(ctor) => signature
                            .ctor(ctor)
                            .and_then(|decl| store.telescope(decl.fields))
                            .map(|fields| u32::try_from(fields.len()).unwrap_or(u32::MAX)),
                        None => Some(branch.names.len()),
                    };
                    // The hypotheses stand after the fields, and the body
                    // after them (`lang.md` 2.6).
                    found = match (bound, store.telescope(branch.hypotheses)) {
                        (Some(bound), Some(list)) => {
                            let mut found = false;
                            for (at, binder) in (0u32..).zip(list) {
                                let under = deeper(bound).saturating_add(at);
                                if mentions(kernel, binder.ty, count, under)? {
                                    found = true;
                                    break;
                                }
                            }
                            let under = deeper(bound).saturating_add(count_of(list.len()));
                            found || mentions(kernel, branch.body, count, under)?
                        }
                        _ => true,
                    };
                }
                if let (false, Some(default)) = (found, data.default) {
                    found = mentions(kernel, default, count, depth)?;
                }
                found
            }
        },
        Term::Fix(id) => match store.fix_data(id) {
            None => true,
            Some(data) => match telescope(kernel, data.telescope)? {
                None => true,
                Some(len) => {
                    mentions(kernel, data.result, count, deeper(len))?
                        || mentions(kernel, data.body, count, deeper(len).saturating_add(1))?
                }
            },
        },
    };
    Ok(found)
}

/// True when a place names one of the `count` variables past the first
/// `depth`, in its head or in an index.
fn mentions_place(
    kernel: &mut Kernel,
    cell: PlaceId,
    count: u32,
    depth: u32,
) -> Result<bool, Refusal> {
    let Some(node) = kernel.store.place(cell) else {
        return Ok(true);
    };
    mentions_place_node(kernel, node, count, depth)
}

fn mentions_place_node(
    kernel: &mut Kernel,
    node: lus_core::term::Place,
    count: u32,
    depth: u32,
) -> Result<bool, Refusal> {
    use lus_core::term::Place;
    Ok(match node {
        Place::Cell(ix) | Place::Abstract(ix) => ix.0 >= depth && ix.0 - depth < count,
        Place::Val(inner) | Place::Proj(inner, ..) => mentions_place(kernel, inner, count, depth)?,
        Place::Index(inner, index) => {
            mentions_place(kernel, inner, count, depth)? || mentions(kernel, index, count, depth)?
        }
        Place::Term(term) => mentions(kernel, term, count, depth)?,
        Place::Static => false,
    })
}

/// A length as a count of binders. No telescope is `u32::MAX` long.
fn count_of(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

fn any(kernel: &mut Kernel, terms: &[TermId], count: u32, depth: u32) -> Result<bool, Refusal> {
    for &term in terms {
        if mentions(kernel, term, count, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A `match`: the scrutinee is typed, and the motive is a type under one
/// binder of the scrutinee's type. The type is the motive at the scrutinee.
/// Which branches there must be and the check of each are in `matching.rs`.
fn match_type(
    kernel: &mut Kernel,
    cx: &Context,
    id: MatchId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let scrutinee_ty = type_of(kernel, cx, data.scrutinee)?;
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
fn fix_type(kernel: &mut Kernel, cx: &Context, id: FixId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    ending::loop_in(kernel, cx, data.unfold, at)?;
    // A local function is of the kind of the type it is checked against. A
    // loop is of the kind of the function it stands in.
    let kind = match (data.kind, cx.opens) {
        (FixKind::Function, Some(kind)) => kind,
        (FixKind::Loop, _) if cx.in_tracked_function() => Kind::Tracked,
        _ => Kind::Runs,
    };
    let function = data.kind == FixKind::Function;
    let cx = &cx.opening(None);
    let (inner, _) = open_telescope(kernel, cx, data.telescope, kind, at)?;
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
    let pi = Value::new(ValueKind::Pi(
        Telescope::of_term(cx.env().clone(), data.telescope),
        Closure::Term {
            env: cx.env().clone(),
            term: data.result,
        },
        pi_class,
    ));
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
    let body_cx = inner.push_as(local, closedness);
    check(kernel, &body_cx, data.body, &result)?;
    if data.unfold == Unfold::Opaque {
        let global = kernel.global;
        let may_not_end = kernel.info.may_not_end.get(global.index() as usize) == Some(&true);
        if !may_not_end {
            return Err(kernel.refuse(at, Why::Ending(global)));
        }
    }
    let stateless = data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0;
    Ok(if stateless { result } else { pi })
}

/// A decided hole: its goal is a closed type, and its type is the goal. The
/// evidence is checked by `arith.rs`. The proof of an equation of a machine
/// extern stands only applied to the literals it is the proof at (`lang.md`
/// 2.15), so it is refused bare.
fn decided_type(kernel: &mut Kernel, id: DecidedId, at: Origin) -> Result<Value, Refusal> {
    if eval::equation_hole(kernel, id).is_some() {
        return Err(kernel.refuse(at, Why::Evidence));
    }
    let goal = decided_goal(kernel, id, at)?;
    arith::check_evidence(kernel, id, at)?;
    Ok(goal)
}

/// The goal of a decided hole, once it is a closed type.
fn decided_goal(kernel: &mut Kernel, id: DecidedId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.decided(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    is_type(kernel, &Context::new().erased(), data.goal)?;
    eval(kernel, &Env::new(), data.goal)
}

// ---- the signature ----------------------------------------------------------

/// Checks one global: its type is a type in the empty context, and its body,
/// when it has one, checks against its type. A definition with no body is
/// `Why::NoBody`. The body stands in an erased position when the table of
/// kinds says the global is erased, and as the body of a tracked function
/// when it says the global is tracked.
pub fn check_global(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_global_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_global_parts(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let cx = Context::new();
    is_type(kernel, &cx.erased(), decl.ty)?;
    let Some(body) = decl.body else {
        return match decl.kind {
            GlobalKind::Def => Err(kernel.refuse_at(decl.ty, Why::NoBody)),
            GlobalKind::Extern => Ok(()),
        };
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let body_cx = match kernel.info.erased.get(id.index() as usize) {
        Some(Kind::Erased) => cx.erased(),
        Some(Kind::Tracked) => cx.tracked_function(),
        Some(Kind::Runs) | None => cx,
    };
    check(kernel, &body_cx, body, &ty)
}

/// Checks one type former: its parameters and indices are telescopes of
/// types, its level is at least the level of every field of every
/// constructor (`lang.md` 1.4), and the class written in front of it fits
/// its fields (2.4). The parameters do not count toward the level.
pub fn check_type_con(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_type_con_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_type_con_parts(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices, level) = (decl.params, decl.indices, decl.level);
    let ctors = decl.ctors.clone();
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(kernel, &cx, params, Kind::Runs, Origin::CHECKER)?;
    open_telescope(kernel, &after_params, indices, Kind::Runs, Origin::CHECKER)?;
    let top = kernel.levels.of_core(level);
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (_, levels) =
            open_telescope(kernel, &after_params, fields, Kind::Runs, Origin::CHECKER)?;
        for (field, from) in levels {
            kernel.levels.at_most(field, top, kernel.global, from);
        }
    }
    class::check_declared(kernel, id)
}

/// Checks one constructor: its fields are a telescope under the parameters of
/// its type, and its result indices check against the index telescope, each
/// with the earlier ones in it.
pub fn check_ctor(kernel: &mut Kernel, id: CtorId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_ctor_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_ctor_parts(kernel: &mut Kernel, id: CtorId) -> Result<(), Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices) = (owner.params, owner.indices);
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(kernel, &cx, params, Kind::Runs, Origin::CHECKER)?;
    let (after_fields, _) = open_telescope(
        kernel,
        &after_params,
        decl.fields,
        Kind::Runs,
        Origin::CHECKER,
    )?;
    let Some(index_binders) = store.telescope(indices) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let results = store.terms(decl.result_indices);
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

    use crate::testing::Program;

    fn local(n: u64) -> Local {
        Local {
            ty: Value::new(ValueKind::U64(n)),
            definition: None,
        }
    }

    fn number(local: Option<&Local>) -> Option<u64> {
        match local?.ty.kind() {
            ValueKind::U64(n) => Some(*n),
            _ => None,
        }
    }

    #[test]
    fn a_local_is_found_by_its_level_and_by_its_index() {
        let cx = Context::new().push(local(0)).push(local(1));
        assert_eq!(cx.depth(), Lvl(2));
        assert_eq!(number(cx.at_level(Lvl(0))), Some(0));
        assert_eq!(number(cx.at_index(Ix(0))), Some(1));
        assert_eq!(number(cx.at_index(Ix(1))), Some(0));
        assert!(cx.at_index(Ix(2)).is_none());
        assert!(cx.at_level(Lvl(2)).is_none());
    }

    #[test]
    fn pushing_keeps_the_context_it_extends() {
        let outer = Context::new().push(local(7));
        let inner = outer.push(local(8));
        assert_eq!(outer.depth(), Lvl(1));
        assert_eq!(inner.depth(), Lvl(2));
    }

    #[test]
    fn a_bound_local_is_its_variable_and_a_defined_one_its_value() {
        let defined = Local {
            definition: Some(Value::new(ValueKind::U64(9))),
            ..local(0)
        };
        let cx = Context::new().push(local(0)).push(defined);
        let values: Vec<Option<u64>> = cx
            .env()
            .values()
            .iter()
            .map(|value| match value.kind() {
                ValueKind::U64(n) => Some(*n),
                ValueKind::Var(Lvl(level), _) => Some(100 + u64::from(*level)),
                _ => None,
            })
            .collect();
        assert_eq!(values, vec![Some(9), Some(100)]);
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

    #[test]
    fn a_literal_has_its_builtin_type_and_none_without_it() {
        let mut program = Program::new();
        let term = program.store.add(Term::U64(1), Origin(3));
        let kernel_refuses = {
            let mut kernel = program.kernel();
            type_of(&mut kernel, &Context::new(), term)
                .err()
                .map(|refusal| refusal.why)
        };
        assert_eq!(kernel_refuses, Some(Why::Malformed));
    }
}
