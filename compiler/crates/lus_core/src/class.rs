//! The class of a type: its multiplicity, `0`, `1` or `*` (`lang.md` 1.1).
//! A variable has the class of its type, so every pass that counts asks
//! here, on the type as it stands at the use.
//!
//! The rules, on a type in weak head normal form:
//!
//! - A sort is `0`: a type never exists at runtime.
//! - A function type is `0` when it is written `0 function`, `*` when it has
//!   a `mut` parameter, and otherwise `0` when its result is of class `0` or
//!   a sort and `*` when it is not: a function value is a code address.
//! - A tuple type is the class written in front of it, or the largest class
//!   of its fields.
//! - A type former applied to its arguments is its declared class, or the
//!   structural fixed point over its constructors with the parameters
//!   replaced by the arguments.
//! - A variable, or a declared former, applied or not, is the class of the
//!   sort that ends its type: unknown for bare `Type`.
//! - `Ptr(T, static)` is `*` and any other `Ptr` is `1`; `Str` is `*`.
//! - A definition, a `match` or a projection that does not reduce is `1`:
//!   what is not known is treated as owned.
//!
//! "Largest" puts `1` above `*` and `*` above `0`. An unknown class counts
//! as `1` wherever a count is made.
//!
//! The structural class of a type former is computed once, with the
//! parameters as unknowns, and kept in the signature as a [`ClassFormula`]:
//! a class, and the parameters whose classes it takes the largest of. The
//! computation is a fixed point: every former being computed starts at `0`
//! and is raised by its fields until nothing moves, so a recursive
//! occurrence adds nothing a field does not add, and mutually recursive
//! formers are computed together.

use std::collections::{BTreeMap, BTreeSet};

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, close_body, eval_at, force_at};
use crate::ids::{Class, GlobalId, Lvl, TypeConId};
use crate::term::{PiClass, SortClass, Written};
use crate::value::{Closure, Elim, Env, Head, Spine, Value};

/// The class of a type, or `Unknown` when nothing says it: a variable whose
/// type ends in bare `Type`, or a type that is still an unknown of the
/// elaborator.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class4 {
    /// `0`.
    Zero,
    /// `1`.
    One,
    /// `*`.
    Many,
    /// Not known here. It counts as `1`.
    Unknown,
}

impl Class4 {
    /// The class a count is made at: an unknown class counts as `1`, since
    /// what is not known is treated as owned.
    pub fn counts_as(self) -> Class {
        match self {
            Class4::Zero => Class::Zero,
            Class4::Many => Class::Many,
            Class4::One | Class4::Unknown => Class::One,
        }
    }

    /// The larger of two classes. `1` is the largest, then an unknown class,
    /// which may be `1`, then `*`, then `0`.
    pub fn join(self, other: Class4) -> Class4 {
        match (self, other) {
            (Class4::One, _) | (_, Class4::One) => Class4::One,
            (Class4::Unknown, _) | (_, Class4::Unknown) => Class4::Unknown,
            (Class4::Many, _) | (_, Class4::Many) => Class4::Many,
            (Class4::Zero, Class4::Zero) => Class4::Zero,
        }
    }
}

impl From<Class> for Class4 {
    fn from(class: Class) -> Class4 {
        match class {
            Class::Zero => Class4::Zero,
            Class::One => Class4::One,
            Class::Many => Class4::Many,
        }
    }
}

/// The class of a type former as a function of its arguments.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClassFormula {
    /// The same class at every instance.
    Constant(Class),
    /// The largest of a class and of the classes of the arguments at these
    /// parameters, in increasing order. `Option(T)` is `Max(Zero, [0])`.
    Max(Class, Vec<u32>),
    /// `*` when the argument at this parameter is the region `static`, and
    /// `1` otherwise: the class of `Ptr` (`lang.md` 2.10).
    ByRegion(u32),
}

/// Whether a type of class `class` is a member of a sort of class `sort`
/// (`lang.md` 1.4). `Type` holds every type, `0 Type` the types of class
/// `0`, `1 Type` those of class `1` or `*`, and `* Type` those of class `*`.
/// An unknown class is taken as `1`: it is what a type variable of bare
/// `Type` is.
pub fn fits(class: Class4, sort: SortClass) -> bool {
    match sort {
        SortClass::Any => true,
        SortClass::Zero => class == Class4::Zero,
        SortClass::One => matches!(class, Class4::One | Class4::Many | Class4::Unknown),
        SortClass::Many => class == Class4::Many,
    }
}

/// The types of the variables a type stands under.
#[derive(Clone, Copy)]
pub enum Locals<'a> {
    /// The type of each variable by its level, the outermost first.
    Types(&'a [Value]),
    /// How many variables there are, and the type of one by its level.
    Lookup(Lvl, &'a dyn Fn(Lvl) -> Option<Value>),
}

impl Locals<'_> {
    /// No variable: the type is closed.
    pub fn closed() -> Locals<'static> {
        Locals::Types(&[])
    }

    /// How many variables there are.
    fn depth(&self) -> u32 {
        match self {
            Locals::Types(types) => count(types.len()),
            Locals::Lookup(depth, _) => depth.0,
        }
    }

    /// The type of the variable at this level.
    fn type_of(&self, level: Lvl) -> Option<Value> {
        match self {
            Locals::Types(types) => types.get(level.0 as usize).cloned(),
            Locals::Lookup(_, lookup) => lookup(level),
        }
    }
}

/// The class of a type that stands under `locals`. The type is forced
/// first, so a definition that returns a type has the class of what it
/// returns.
pub fn class_of(cx: &Cx, locals: Locals<'_>, ty: &Value) -> Result<Class4, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    let found = walk.class(ty.clone(), 0)?;
    // No parameter is an unknown here, so the formula holds none.
    Ok(found.base)
}

/// The class formula of a type former: its declared class, or the
/// structural one. It is computed once and kept in the signature until a
/// former changes.
pub fn formula(cx: &Cx, id: TypeConId) -> Result<ClassFormula, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    if let Some(class) = decl.class {
        return Ok(ClassFormula::Constant(class));
    }
    if let Some(kept) = cx.signature().class_formula(id) {
        return Ok(kept.clone());
    }
    structural(cx, id)
}

/// The structural class of a type former, whatever class it declares: `0`
/// when no constructor has a field of class `1` or `*`, and otherwise the
/// largest class among its fields (`lang.md` 2.4). A field written `0` adds
/// nothing and one written `1` adds `1`. It is the fixed point over every
/// former whose class is not known yet, and each of those is kept in the
/// signature.
pub fn structural(cx: &Cx, id: TypeConId) -> Result<ClassFormula, CoreError> {
    let mut fixpoint = Fixpoint::default();
    fixpoint.guesses.insert(id, Sym::zero());
    let mut rounds: u32 = 0;
    loop {
        rounds = rounds.saturating_add(1);
        if rounds >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        fixpoint.changed = false;
        let formers: Vec<TypeConId> = fixpoint.guesses.keys().copied().collect();
        for former in formers {
            let body = fields_class(cx, former, &mut fixpoint)?;
            let guess = fixpoint
                .guesses
                .get(&former)
                .cloned()
                .unwrap_or_else(Sym::zero);
            let raised = guess.clone().join(body);
            if raised != guess {
                fixpoint.changed = true;
                fixpoint.guesses.insert(former, raised);
            }
        }
        if !fixpoint.changed {
            break;
        }
    }
    for (former, guess) in &fixpoint.guesses {
        let declared = cx.signature().type_con(*former).and_then(|decl| decl.class);
        if declared.is_none() {
            cx.signature().keep_class_formula(*former, guess.formula());
        }
    }
    Ok(fixpoint
        .guesses
        .get(&id)
        .map_or(ClassFormula::Constant(Class::Zero), Sym::formula))
}

/// The formers of one structural computation and their classes so far.
#[derive(Default)]
struct Fixpoint {
    guesses: BTreeMap<TypeConId, Sym>,
    /// True when a pass over the formers raised a guess or met a former it had not seen.
    changed: bool,
}

/// The class of the fields of every constructor of a former, over fresh
/// variables for its parameters, which stand for themselves.
fn fields_class(cx: &Cx, id: TypeConId, fixpoint: &mut Fixpoint) -> Result<Sym, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let params = cx
        .store()
        .telescope(decl.params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let ctors = decl.ctors.clone();
    let mut walk = Walk::new(cx, Locals::closed(), Some(fixpoint));
    walk.params = count(params.len());
    let mut env = Env::empty();
    for binder in &params {
        let ty = eval_at(cx, &env, binder.ty, 0)?;
        env = env.push(Value::var(walk.level()));
        walk.inner.push(ty);
    }
    let mut found = Sym::zero();
    for ctor in ctors {
        let fields = cx
            .signature()
            .ctor(ctor)
            .and_then(|decl| cx.store().telescope(decl.fields))
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut pushed = 0;
        let class = walk.fields(&fields, env.clone(), &mut pushed, 0);
        walk.close(pushed);
        found = found.join(class?);
    }
    Ok(found)
}

/// A class that may still wait on the classes of some parameters: the
/// largest of `base` and of theirs.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Sym {
    base: Class4,
    params: BTreeSet<u32>,
}

impl Sym {
    fn zero() -> Sym {
        Sym::constant(Class4::Zero)
    }

    fn constant(base: Class4) -> Sym {
        Sym {
            base,
            params: BTreeSet::new(),
        }
    }

    fn param(index: u32) -> Sym {
        Sym {
            base: Class4::Zero,
            params: BTreeSet::from([index]),
        }
    }

    fn join(mut self, other: Sym) -> Sym {
        self.base = self.base.join(other.base);
        self.params.extend(other.params);
        // `1` is the largest class: no parameter can raise it.
        if self.base == Class4::One {
            self.params.clear();
        }
        self
    }

    /// The formula this stands for. A field of unknown class counts as `1`.
    fn formula(&self) -> ClassFormula {
        let base = self.base.counts_as();
        if base == Class::One || self.params.is_empty() {
            return ClassFormula::Constant(base);
        }
        ClassFormula::Max(base, self.params.iter().copied().collect())
    }
}

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are what the walk opened, and `inner` holds
/// their types. During a structural computation the first `params` of them
/// are the parameters of the former, which stand for themselves.
struct Walk<'a, 'f> {
    cx: &'a Cx,
    outer: Locals<'a>,
    inner: Vec<Value>,
    params: u32,
    fixpoint: Option<&'f mut Fixpoint>,
}

impl<'a, 'f> Walk<'a, 'f> {
    fn new(cx: &'a Cx, outer: Locals<'a>, fixpoint: Option<&'f mut Fixpoint>) -> Self {
        Walk {
            cx,
            outer,
            inner: Vec::new(),
            params: 0,
            fixpoint,
        }
    }

    /// The level the next variable the walk opens takes.
    fn level(&self) -> Lvl {
        Lvl(self.outer.depth().saturating_add(count(self.inner.len())))
    }

    fn type_of(&self, level: Lvl) -> Option<Value> {
        let depth = self.outer.depth();
        if level.0 >= depth {
            return self.inner.get((level.0 - depth) as usize).cloned();
        }
        self.outer.type_of(level)
    }

    /// The parameter a variable stands for, when the walk computes the
    /// structural class of a former and the variable is one of its
    /// parameters.
    fn param_of(&self, level: Lvl) -> Option<u32> {
        let index = level.0.checked_sub(self.outer.depth())?;
        (self.fixpoint.is_some() && index < self.params).then_some(index)
    }

    fn class(&mut self, ty: Value, rec: u32) -> Result<Sym, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(self.cx, ty, rec)?;
        match forced {
            Value::Sort(..) => Ok(Sym::zero()),
            Value::Pi(closure, class) => self.function(&closure, class, next),
            Value::TupleTy(_, Some(class)) => Ok(Sym::constant(class.into())),
            Value::TupleTy(closure, None) => self.tuple(&closure, next),
            Value::TypeCon(id, args) => self.type_con(id, &args, next),
            Value::Rigid(head, spine) => self.stuck(head, &spine, next),
            // A type the elaborator has not found yet.
            Value::Flex(..) => Ok(Sym::constant(Class4::Unknown)),
            // What forcing leaves glued is a local function waiting for its
            // arguments, and nothing else here is a type: what is not known
            // is treated as owned.
            Value::Unfold(..)
            | Value::Lam(_)
            | Value::Tuple(..)
            | Value::Ctor(..)
            | Value::Nat(_)
            | Value::U64(_)
            | Value::Str(_)
            | Value::Join(_) => Ok(Sym::constant(Class4::One)),
        }
    }

    /// A function type: its written class, or `0` when its result is of
    /// class `0` or a sort and `*` otherwise.
    fn function(&mut self, closure: &Closure, class: PiClass, rec: u32) -> Result<Sym, CoreError> {
        match class {
            PiClass::Zero => return Ok(Sym::zero()),
            PiClass::Runs => return Ok(Sym::constant(Class4::Many)),
            PiClass::Computed => {}
        }
        let fresh = self.open(closure, rec)?;
        let result = close_body(self.cx, closure, &fresh, rec);
        let result = match result {
            Ok(result) => self.class(result, rec),
            Err(error) => Err(error),
        };
        self.close(fresh.len());
        let result = result?;
        // A result that waits on a parameter may be `0` at one instance and
        // not at another; the formula cannot say "`0` when that is", so the
        // function type is taken to run.
        if result.base == Class4::Zero && result.params.is_empty() {
            Ok(Sym::zero())
        } else {
            Ok(Sym::constant(Class4::Many))
        }
    }

    /// A tuple type with no written class: the largest class of its fields.
    /// A field written `0` adds nothing, and one written `1` adds `1`.
    fn tuple(&mut self, closure: &Closure, rec: u32) -> Result<Sym, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut pushed = 0;
        let found = self.fields(&binders, closure.env.clone(), &mut pushed, rec);
        self.close(pushed);
        found
    }

    /// The largest class of a run of fields, each opened for the ones after
    /// it. `pushed` counts the types it left in scope.
    fn fields(
        &mut self,
        binders: &[crate::term::Binder],
        mut env: Env,
        pushed: &mut usize,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        let mut found = Sym::zero();
        for binder in binders {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let class = match binder.written {
                Written::Ghost => Sym::zero(),
                Written::Once => Sym::constant(Class4::One),
                Written::None => self.class(ty.clone(), rec)?,
            };
            found = found.join(class);
            env = env.push(Value::var(self.level()));
            self.inner.push(ty);
            *pushed = pushed.saturating_add(1);
        }
        Ok(found)
    }

    /// A type former applied to its arguments.
    fn type_con(&mut self, id: TypeConId, args: &[Value], rec: u32) -> Result<Sym, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        if let Some(class) = decl.class {
            return Ok(Sym::constant(class.into()));
        }
        let formula = match self.cx.signature().class_formula(id) {
            Some(kept) => kept.clone(),
            None => match self.fixpoint.as_deref_mut() {
                // Inside a structural computation the former joins it.
                Some(fixpoint) => match fixpoint.guesses.get(&id) {
                    Some(guess) => guess.formula(),
                    None => {
                        fixpoint.guesses.insert(id, Sym::zero());
                        fixpoint.changed = true;
                        ClassFormula::Constant(Class::Zero)
                    }
                },
                None => structural(self.cx, id)?,
            },
        };
        self.instance(&formula, args, rec)
    }

    /// A formula at the arguments it is applied to. An argument that is not
    /// there is a former not applied in full, which is no type.
    fn instance(
        &mut self,
        formula: &ClassFormula,
        args: &[Value],
        rec: u32,
    ) -> Result<Sym, CoreError> {
        match formula {
            ClassFormula::Constant(class) => Ok(Sym::constant((*class).into())),
            ClassFormula::Max(class, params) => {
                let mut found = Sym::constant((*class).into());
                for param in params {
                    let class = match args.get(*param as usize) {
                        Some(arg) => self.class(arg.clone(), rec)?,
                        None => Sym::constant(Class4::One),
                    };
                    found = found.join(class);
                }
                Ok(found)
            }
            ClassFormula::ByRegion(param) => {
                let Some(region) = args.get(*param as usize) else {
                    return Ok(Sym::constant(Class4::One));
                };
                let region = force_at(self.cx, region.clone(), rec)?;
                let is_static = match (&region, self.cx.signature().builtins().static_region) {
                    (Value::Rigid(Head::Global(id), spine), Some(static_region)) => {
                        *id == static_region && spine.is_empty()
                    }
                    _ => false,
                };
                Ok(Sym::constant(if is_static {
                    Class4::Many
                } else {
                    Class4::One
                }))
            }
        }
    }

    /// A value stuck on a variable, a global with no body, or a definition
    /// that does not unfold.
    fn stuck(&mut self, head: Head, spine: &Spine, rec: u32) -> Result<Sym, CoreError> {
        // A projection or a `match` that does not reduce is `1`.
        if spine.iter().any(|elim| !matches!(elim, Elim::App(_))) {
            return Ok(Sym::constant(Class4::One));
        }
        match head {
            Head::Var(level) => {
                if spine.is_empty()
                    && let Some(index) = self.param_of(level)
                {
                    return Ok(Sym::param(index));
                }
                match self.type_of(level) {
                    Some(ty) => self.ending_sort(ty, spine, rec),
                    None => Ok(Sym::constant(Class4::Unknown)),
                }
            }
            Head::Global(id) => self.global(id, spine, rec),
            Head::Fix(..) | Head::Decided(_) => Ok(Sym::constant(Class4::One)),
        }
    }

    /// A global applied to what the spine holds: `Ptr` and `Str` by their
    /// rules, a declared former by its sort, a definition that does not
    /// unfold as `1`.
    fn global(&mut self, id: GlobalId, spine: &Spine, rec: u32) -> Result<Sym, CoreError> {
        let builtins = self.cx.signature().builtins();
        if builtins.str_type == Some(id) {
            return Ok(Sym::constant(Class4::Many));
        }
        if builtins.ptr == Some(id) {
            let args: Vec<Value> = match spine.as_slice() {
                [Elim::App(args)] => args.to_vec(),
                _ => Vec::new(),
            };
            return self.instance(&ClassFormula::ByRegion(1), &args, rec);
        }
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Ok(Sym::constant(Class4::One));
        }
        let ty = eval_at(self.cx, &Env::empty(), decl.ty, rec)?;
        self.ending_sort(ty, spine, rec)
    }

    /// The class of the sort that ends `ty` once it is applied to what the
    /// spine holds: `* Type` gives `*`, bare `Type` gives an unknown class.
    /// A head whose type ends in no sort there is no type, and is `1`.
    fn ending_sort(&mut self, ty: Value, spine: &Spine, rec: u32) -> Result<Sym, CoreError> {
        let mut current = force_at(self.cx, ty, rec)?;
        for elim in spine {
            let Elim::App(args) = elim else {
                return Ok(Sym::constant(Class4::One));
            };
            let Value::Pi(closure, _) = &current else {
                return Ok(Sym::constant(Class4::One));
            };
            let result = close_body(self.cx, closure, args, rec)?;
            current = force_at(self.cx, result, rec)?;
        }
        Ok(Sym::constant(match current {
            Value::Sort(_, SortClass::Any) => Class4::Unknown,
            Value::Sort(_, SortClass::Zero) => Class4::Zero,
            Value::Sort(_, SortClass::One) => Class4::One,
            Value::Sort(_, SortClass::Many) => Class4::Many,
            _ => Class4::One,
        }))
    }

    /// Opens a telescope over fresh variables, with the type of each in
    /// scope for the ones after it, and gives the variables. The caller
    /// closes as many as it got.
    fn open(&mut self, closure: &Closure, rec: u32) -> Result<Vec<Value>, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = closure.env.clone();
        let mut fresh = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => ty,
                Err(error) => {
                    self.close(fresh.len());
                    return Err(error);
                }
            };
            let var = Value::var(self.level());
            env = env.push(var.clone());
            fresh.push(var);
            self.inner.push(ty);
        }
        Ok(fresh)
    }

    /// Drops the types of the last `opened` variables.
    fn close(&mut self, opened: usize) {
        let keep = self.inner.len().saturating_sub(opened);
        self.inner.truncate(keep);
    }
}

/// A length as a `u32`. A telescope never holds more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_is_the_largest_class_and_an_unknown_one_comes_next() {
        use Class4::{Many, One, Unknown, Zero};
        assert_eq!(Zero.join(Many), Many);
        assert_eq!(Many.join(Unknown), Unknown);
        assert_eq!(Unknown.join(One), One);
        assert_eq!(Zero.join(Zero), Zero);
        for class in [Zero, One, Many, Unknown] {
            assert_eq!(class.join(Zero), class);
            assert_eq!(class.join(One), One);
        }
    }

    #[test]
    fn an_unknown_class_counts_as_one() {
        assert_eq!(Class4::Unknown.counts_as(), Class::One);
        assert_eq!(Class4::Zero.counts_as(), Class::Zero);
        assert_eq!(Class4::Many.counts_as(), Class::Many);
        assert_eq!(Class4::One.counts_as(), Class::One);
    }

    #[test]
    fn a_class_on_type_selects_the_types_of_that_class() {
        use Class4::{Many, One, Unknown, Zero};
        for class in [Zero, One, Many, Unknown] {
            assert!(fits(class, SortClass::Any));
        }
        assert!(fits(Zero, SortClass::Zero));
        assert!(!fits(Many, SortClass::Zero));
        // A copyable value may be used once.
        assert!(fits(Many, SortClass::One));
        assert!(fits(One, SortClass::One));
        assert!(fits(Unknown, SortClass::One));
        assert!(!fits(Zero, SortClass::One));
        assert!(fits(Many, SortClass::Many));
        assert!(!fits(One, SortClass::Many));
        assert!(!fits(Unknown, SortClass::Many));
    }

    #[test]
    fn a_formula_waits_only_on_parameters_below_one() {
        let sym = Sym::param(1).join(Sym::param(0));
        assert_eq!(sym.formula(), ClassFormula::Max(Class::Zero, vec![0, 1]));
        let owned = sym.join(Sym::constant(Class4::One));
        assert_eq!(owned.formula(), ClassFormula::Constant(Class::One));
        assert_eq!(
            Sym::constant(Class4::Unknown).formula(),
            ClassFormula::Constant(Class::One)
        );
        assert_eq!(Sym::zero().formula(), ClassFormula::Constant(Class::Zero));
    }
}
