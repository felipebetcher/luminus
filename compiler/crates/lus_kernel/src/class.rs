//! The class of a type (`lang.md` 1.1, 1.3 rule 2, 1.4, 2.4, 2.5): whether a
//! value of it is erased, owned or copyable. Every type has one, read off the
//! type after substitution, and a variable has the class of its type. The
//! kernel reads it here on its own values, and counts every use by it.
//!
//! A class is one of four answers: the three of the language, and `Unknown`
//! for a type whose class the text does not fix, a variable of bare `Type`.
//! `Unknown` counts as `1` (`lang.md` 1.3, rule 2).

use std::collections::BTreeMap;

use lus_core::ids::{Class, GlobalId, Lvl, Origin, TypeConId};
use lus_core::term::{Binder, PiClass, SortClass, Written};

use crate::eval::{binder_type, binders, enter, leave, open, whnf};
use crate::typing::{Context, Local};
use crate::value::{Elim, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The class of a type, or `Unknown` when the type does not say it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class4 {
    /// `0`: a value of it never exists at runtime.
    Zero,
    /// `1`: a value of it is used exactly once.
    One,
    /// `*`: a value of it is used any number of times.
    Many,
    /// Not known: a variable of bare `Type`, or what is made of one.
    Unknown,
}

impl Class4 {
    /// The answer that is this class.
    pub fn of(class: Class) -> Class4 {
        match class {
            Class::Tracked => unreachable!("the kernel does not read `tracked`"),
            Class::Zero => Class4::Zero,
            Class::One => Class4::One,
            Class::Many => Class4::Many,
        }
    }

    /// The class of a whole made of two parts: the larger one, where `1` is
    /// larger than `*` (`lang.md` 2.4). A part not known leaves the whole not
    /// known, unless the other part is `1`, which is the largest of all.
    pub fn join(self, other: Class4) -> Class4 {
        use Class4::{Many, One, Unknown, Zero};
        match (self, other) {
            (One, _) | (_, One) => One,
            (Unknown, _) | (_, Unknown) => Unknown,
            (Many, _) | (_, Many) => Many,
            (Zero, Zero) => Zero,
        }
    }

    /// The class a use is counted at: what is not known counts as `1`
    /// (`lang.md` 1.3, rule 2).
    pub fn counted(self) -> Class {
        match self {
            Class4::Zero => Class::Zero,
            Class4::One | Class4::Unknown => Class::One,
            Class4::Many => Class::Many,
        }
    }
}

/// True when a type of class `class` is a member of `c Type` (`lang.md`
/// 1.3, rule 2): `* Type` holds the types of class `*`, `1 Type` those of
/// class `1` or `*`, `0 Type` those of class `0`, and `Type` every type. A
/// class not known is a member of `1 Type` and of `Type` only: it counts as
/// `1`, and the type that stands for it is checked where that type is
/// given.
pub fn fits(class: Class4, sort: SortClass) -> bool {
    match sort {
        SortClass::Any => true,
        SortClass::Tracked => unreachable!("the kernel does not read `tracked`"),
        SortClass::Zero => class == Class4::Zero,
        SortClass::One => matches!(class, Class4::One | Class4::Many | Class4::Unknown),
        SortClass::Many => class == Class4::Many,
    }
}

/// The class of the sort class written on `Type`, as the class of a type
/// whose type ends in that sort (`lang.md` 1.3, rule 2): bare `Type` does not
/// say it.
fn of_sort(sort: SortClass) -> Class4 {
    match sort {
        SortClass::Any => Class4::Unknown,
        SortClass::Tracked => unreachable!("the kernel does not read `tracked`"),
        SortClass::Zero => Class4::Zero,
        SortClass::One => Class4::One,
        SortClass::Many => Class4::Many,
    }
}

/// The class a binder whose type is `ty` counts at, under what is written at
/// the head of its type (`lang.md` 1.2): `0 T` is a ghost, `1 T` is used
/// once, and with nothing written the binder has the class of its type.
pub fn counting(
    kernel: &mut Kernel,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Class, Refusal> {
    match written {
        Written::Tracked => unreachable!("the kernel does not read `tracked`"),
        Written::Ghost => Ok(Class::Zero),
        Written::Once => Ok(Class::One),
        Written::None => Ok(class_of(kernel, cx, ty)?.counted()),
    }
}

/// Checks what is written at the head of a binder's type against the type
/// (`lang.md` 1.2): `1 T` fits a type of class `*`, or of a class not known,
/// whose instance may be `*`; on a type of class `1` it says what the type
/// says, and on one of class `0` what the type cannot be. `0 T` fits every
/// type.
pub fn check_written(
    kernel: &mut Kernel,
    cx: &Context,
    written: Written,
    ty: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    if written != Written::Once {
        return Ok(());
    }
    match class_of(kernel, cx, ty)? {
        Class4::Many | Class4::Unknown => Ok(()),
        Class4::Zero | Class4::One => Err(kernel.refuse(at, Why::Class)),
    }
}

/// The class of the type `ty`, whose variables are the locals of `cx`
/// (`lang.md` 1.3, rule 2).
pub fn class_of(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Class4, Refusal> {
    let mut walk = Walk {
        kernel,
        in_progress: Vec::new(),
        touched: None,
    };
    walk.class_of(cx, ty)
}

/// What a `0 function` or a definition's type says of the definition
/// (`lang.md` 1.2, 2.5): `Some(true)` when it is erased, `Some(false)` when
/// it runs, and `None` when the class of its result is not known and the
/// body decides. A function type is read down its chain of results: `0
/// function` is erased, a function type with a `mut` parameter runs, and any
/// other has the class of what it finally gives.
pub fn erased_by_type(kernel: &mut Kernel, ty: &Value) -> Result<Option<bool>, Refusal> {
    let mut cx = Context::new();
    let mut ty = ty.clone();
    loop {
        let normal = whnf(kernel, &ty)?;
        let ValueKind::Pi(telescope, closure, class) = normal.kind() else {
            return Ok(match class_of(kernel, &cx, &normal)? {
                Class4::Zero => Some(true),
                Class4::One | Class4::Many => Some(false),
                Class4::Unknown => None,
            });
        };
        match class {
            PiClass::Tracked => unreachable!("the kernel does not read `tracked`"),
            PiClass::Zero => return Ok(Some(true)),
            PiClass::Runs => return Ok(Some(false)),
            PiClass::Computed => {
                if crate::typing::lends_to_write(kernel, telescope)? {
                    return Ok(Some(false));
                }
            }
        }
        let (inner, vars) = open_binders(kernel, &cx, telescope)?;
        ty = open(kernel, closure, &vars, Origin::CHECKER)?;
        cx = inner;
    }
}

/// Goes under the binders of a telescope: each is a local of its type, a
/// variable of the next level. It gives the context with them in scope and
/// their variables.
pub fn open_binders(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: &Telescope,
) -> Result<(Context, Vec<Value>), Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut inner = cx.clone();
    let mut vars = Vec::with_capacity(list.len());
    for binder in &list {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    Ok((inner, vars))
}

/// Checks the class written in front of a `type` against its fields
/// (`lang.md` 2.4): `0 type` and `1 type` are always accepted, and `* type`
/// is refused when a runtime field is owned, or of a class not known, which
/// counts as owned. A field of class `0` is no runtime field, so a `* type`
/// whose structural class is `0` is accepted.
pub fn check_declared(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if decl.class != Some(Class::Many) {
        return Ok(());
    }
    let (params, ctors) = (decl.params, decl.ctors.clone());
    let store = kernel.store;
    // The fields are read over the parameters as variables, and a field that
    // is a parameter is read as the parameter's sort says: the class is
    // declared for every instance.
    let telescope = Telescope::of_term(crate::value::Env::new(), params);
    let (cx, vars) = open_binders(kernel, &Context::new(), &telescope)?;
    let count = vars.len();
    let mut walk = Walk {
        kernel,
        in_progress: Vec::new(),
        touched: None,
    };
    for ctor in ctors {
        let Some(fields) = walk
            .kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| store.telescope(decl.fields))
            .map(<[Binder]>::to_vec)
        else {
            return Err(walk.refuse(Why::Malformed));
        };
        let mut inner = cx.clone();
        let mut values = vars.clone();
        for binder in &fields {
            let env = crate::value::Env::new().extend(&values);
            let ty = crate::eval::eval(walk.kernel, &env, binder.ty)?;
            let class = match binder.written {
                Written::Tracked => unreachable!("the kernel does not read `tracked`"),
                Written::Ghost => Class4::Zero,
                Written::Once => Class4::One,
                Written::None => {
                    let formula = walk.formula_of(&inner, &ty, count)?;
                    walk.evaluate(&inner, &formula, &vars)?
                }
            };
            if matches!(class, Class4::One | Class4::Unknown) {
                return Err(walk.kernel.refuse_at(binder.ty, Why::Class));
            }
            values.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
    }
    Ok(())
}

/// The class of a type former's instance as an expression over its
/// parameters. A field that is a parameter has the class of the argument,
/// which is known only at the instance.
#[derive(Clone, Debug)]
pub enum Formula {
    /// A class that no argument changes.
    Constant(Class4),
    /// The class of the argument at that position.
    Param(usize),
    /// The largest of these.
    Max(Vec<Formula>),
    /// A function type whose result has that class: `0` when the result is
    /// `0`, `*` otherwise (`lang.md` 2.5).
    Runs(Box<Formula>),
    /// A `Ptr` whose region is the argument at position `region`: copyable
    /// in static memory, where its content `item` must be copyable too, and
    /// owned anywhere else (`lang.md` 2.10).
    Region {
        /// The position of the region among the arguments.
        region: usize,
        /// The class of what the `Ptr` points to.
        item: Box<Formula>,
    },
    /// A `Ptr` into static memory whose content has that class: `*`, and
    /// refused when the content is not copyable (`lang.md` 2.10).
    Static(Box<Formula>),
}

/// The walk of one question: the formers whose formula is being computed, the
/// outermost first, and the first of them a recursive occurrence reached.
struct Walk<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    in_progress: Vec<TypeConId>,
    touched: Option<usize>,
}

impl Walk<'_, '_> {
    fn refuse(&self, why: Why) -> Refusal {
        self.kernel.refuse(Origin::CHECKER, why)
    }

    /// The class of `ty` in `cx`, one step deeper: a type nested past the
    /// kernel's depth is `Why::Limit`, as everywhere else.
    fn class_of(&mut self, cx: &Context, ty: &Value) -> Result<Class4, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let class = self.class_of_type(cx, ty);
        leave(self.kernel);
        class
    }

    fn class_of_type(&mut self, cx: &Context, ty: &Value) -> Result<Class4, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        let builtins = *self.kernel.signature.builtins();
        match ty.kind() {
            // A type never exists at runtime (`lang.md` 1.3, rule 3).
            ValueKind::Sort(..) => Ok(Class4::Zero),
            ValueKind::Pi(telescope, closure, class) => match class {
                PiClass::Tracked => unreachable!("the kernel does not read `tracked`"),
                PiClass::Zero => Ok(Class4::Zero),
                PiClass::Runs => Ok(Class4::Many),
                // A function that writes a cell runs, whatever it gives.
                PiClass::Computed if crate::typing::lends_to_write(self.kernel, telescope)? => {
                    Ok(Class4::Many)
                }
                PiClass::Computed => {
                    let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
                    let result = open(self.kernel, closure, &vars, Origin::CHECKER)?;
                    // A lemma or a family is `0`; any other function value is
                    // a code address, and copied (`lang.md` 2.5).
                    Ok(match self.class_of(&inner, &result)? {
                        Class4::Zero => Class4::Zero,
                        _ => Class4::Many,
                    })
                }
            },
            // A mark in front of a tuple type states another class, and the
            // only one it may state is `0` (`lang.md` 2.13): a tuple type
            // written `1` or `*` would count its fields at a class they do
            // not have.
            ValueKind::TupleTy(_, Some(Class::Zero)) => Ok(Class4::Zero),
            ValueKind::TupleTy(_, Some(_)) => Err(self.refuse(Why::Class)),
            ValueKind::TupleTy(telescope, None) => {
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                let mut class = Class4::Zero;
                for binder in &list {
                    let field = binder_type(self.kernel, telescope, binder, &vars)?;
                    class = class.join(self.field(&inner, binder, &field)?);
                    vars.push(Value::var(inner.depth()));
                    inner = inner.push(Local {
                        ty: field,
                        definition: None,
                    });
                }
                Ok(class)
            }
            ValueKind::TypeCon(id, args) => {
                let declared = self.kernel.signature.type_con(*id).map(|decl| decl.class);
                match declared {
                    None => Err(self.refuse(Why::Malformed)),
                    Some(Some(class)) => Ok(Class4::of(class)),
                    Some(None) => {
                        let formula = self.formula(*id)?;
                        self.evaluate(cx, &formula, args)
                    }
                }
            }
            ValueKind::Global(id, spine) => {
                if Some(*id) == builtins.str_type && spine.is_empty() {
                    return Ok(Class4::Many);
                }
                if Some(*id) == builtins.ptr && self.in_static(spine)? {
                    return self.static_pointer(cx, spine);
                }
                self.global(*id, spine)
            }
            ValueKind::Var(lvl, spine) => self.variable(cx, *lvl, spine),
            // A local function that does not unfold, or a hole, standing as a
            // type: stuck, and a stuck type is owned (`lang.md` 1.3, rule 2).
            ValueKind::Fix(..) | ValueKind::Decided(..) => Ok(Class4::One),
            // An array has the class of its element, and no element at all
            // is copyable (`lang.md` 2.10).
            ValueKind::Array(elem, len) => {
                let len = whnf(self.kernel, len)?;
                if matches!(len.kind(), ValueKind::Nat(zero) if *zero == num_bigint::BigUint::ZERO)
                {
                    return Ok(Class4::Many);
                }
                self.class_of(cx, elem)
            }
            // A reader is copied and a writer is unique (`lang.md` 4.6).
            ValueKind::Ref(..) => Ok(Class4::Many),
            ValueKind::Mut(..) => Ok(Class4::One),
            ValueKind::Lent(..) | ValueKind::Place(_) | ValueKind::Memory(..) => {
                Err(self.refuse(Why::Malformed))
            }
            ValueKind::Lam(..)
            | ValueKind::Tuple(_)
            | ValueKind::Ctor(..)
            | ValueKind::Nat(_)
            | ValueKind::U64(_)
            | ValueKind::Str(_) => Err(self.refuse(Why::Malformed)),
        }
    }

    /// The class a field or a binder counts at in a whole, under what is
    /// written at the head of its type: a ghost adds nothing, and a copyable
    /// value used once is owned.
    fn field(&mut self, cx: &Context, binder: &Binder, ty: &Value) -> Result<Class4, Refusal> {
        match binder.written {
            Written::Tracked => unreachable!("the kernel does not read `tracked`"),
            Written::Ghost => Ok(Class4::Zero),
            Written::Once => Ok(Class4::One),
            Written::None => self.class_of(cx, ty),
        }
    }

    /// True when a `Ptr` is into static memory: its region, the argument
    /// after the type, is the builtin `static` (`lang.md` 2.10).
    fn in_static(&mut self, spine: &[Elim]) -> Result<bool, Refusal> {
        let [Elim::App(args)] = spine else {
            return Ok(false);
        };
        let Some(region) = args.get(1) else {
            return Ok(false);
        };
        self.is_static(region)
    }

    /// A `Ptr` into static memory is copied, so what it points to must be
    /// copyable too (`lang.md` 2.10): two copies would move one owned value
    /// out twice.
    fn static_pointer(&mut self, cx: &Context, spine: &[Elim]) -> Result<Class4, Refusal> {
        let item = match spine {
            [Elim::App(args)] => args.first().cloned(),
            _ => None,
        };
        let Some(item) = item else {
            return Err(self.refuse(Why::Malformed));
        };
        let class = self.class_of(cx, &item)?;
        self.copied_through_static(class)
    }

    /// The class of a `Ptr` into static memory whose content is of class
    /// `item`: `*`, or `Why::Class` when the content is not copyable.
    fn copied_through_static(&self, item: Class4) -> Result<Class4, Refusal> {
        match item {
            Class4::Many => Ok(Class4::Many),
            Class4::Zero | Class4::One | Class4::Unknown => Err(self.refuse(Why::Class)),
        }
    }

    fn is_static(&mut self, region: &Value) -> Result<bool, Refusal> {
        let Some(static_region) = self.kernel.signature.builtins().static_region else {
            return Ok(false);
        };
        let region = whnf(self.kernel, region)?;
        Ok(
            matches!(region.kind(), ValueKind::Global(id, spine) if *id == static_region && spine.is_empty()),
        )
    }

    /// A global that stays a head: a declared former has the class of the sort
    /// its type ends in, and a definition that does not reduce is stuck, and
    /// owned (`lang.md` 1.3, rule 2).
    fn global(&mut self, id: GlobalId, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(Why::Malformed));
        };
        if decl.body.is_some() {
            return Ok(Class4::One);
        }
        let ty = crate::eval::eval(self.kernel, &crate::value::Env::new(), decl.ty)?;
        let head = Value::new(ValueKind::Global(id, Vec::new()));
        self.ending_sort(&head, &ty, spine)
    }

    /// A variable at the head: the class of the sort its type ends in
    /// (`lang.md` 1.3, rule 2). A variable the context does not hold is not
    /// known.
    fn variable(&mut self, cx: &Context, lvl: Lvl, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(ty) = cx.at_level(lvl).map(|local| local.ty.clone()) else {
            return Ok(Class4::Unknown);
        };
        self.ending_sort(&Value::var(lvl), &ty, spine)
    }

    /// The class of the sort that the type `ty` of the head `head` ends in
    /// once the head is given the eliminations of `spine`. A call opens the
    /// function type, and a projection takes the type of that field of a
    /// tuple or a record: `ord.less(a, b)`, with `ord: Ord(T)`, is of the
    /// class of the sort `less` gives (`lang.md` 4.7). A `match` on the way
    /// is stuck, and owned; a type that ends in no sort is no type family,
    /// and what stands there is stuck too.
    fn ending_sort(&mut self, head: &Value, ty: &Value, spine: &[Elim]) -> Result<Class4, Refusal> {
        let mut ty = ty.clone();
        let mut value = head.clone();
        for elim in spine {
            let normal = whnf(self.kernel, &ty)?;
            match elim {
                Elim::App(args) => {
                    let ValueKind::Pi(_, closure, _) = normal.kind() else {
                        return Ok(Class4::One);
                    };
                    ty = open(self.kernel, closure, args, Origin::CHECKER)?;
                    value = crate::eval::apply(self.kernel, &value, args.clone(), Origin::CHECKER)?;
                }
                Elim::Proj(field) => {
                    let Some(field_ty) = self.field_type(&normal, &value, *field)? else {
                        return Ok(Class4::One);
                    };
                    ty = field_ty;
                    value = crate::eval::project(self.kernel, &value, *field, Origin::CHECKER)?;
                }
                Elim::Match(..) => return Ok(Class4::One),
            }
        }
        match whnf(self.kernel, &ty)?.kind() {
            ValueKind::Sort(_, sort) => Ok(of_sort(*sort)),
            _ => Ok(Class4::One),
        }
    }

    /// The type of the field `field` of `value`, whose type in weak head
    /// normal form is `ty`: a field of a tuple type, or of a record, a type
    /// of one constructor that refines no index, with the earlier fields
    /// read off `value`. `None` for any other type.
    fn field_type(
        &mut self,
        ty: &Value,
        value: &Value,
        field: u32,
    ) -> Result<Option<Value>, Refusal> {
        let at = Origin::CHECKER;
        let (telescope, list) = match ty.kind() {
            ValueKind::TupleTy(telescope, _) => {
                (telescope.clone(), binders(self.kernel, telescope, at)?)
            }
            ValueKind::TypeCon(id, args) => {
                let Some((telescope, list)) = self.record(*id, args)? else {
                    return Ok(None);
                };
                (telescope, list)
            }
            _ => return Ok(None),
        };
        let Some(binder) = list.get(field as usize) else {
            return Ok(None);
        };
        let mut earlier = Vec::with_capacity(field as usize);
        for number in 0..field {
            earlier.push(crate::eval::project(self.kernel, value, number, at)?);
        }
        Ok(Some(binder_type(
            self.kernel,
            &telescope,
            binder,
            &earlier,
        )?))
    }

    /// The fields of the former `id` at the parameters `args`, as a telescope
    /// over them, when it is a record: one constructor that refines no index.
    fn record(
        &mut self,
        id: TypeConId,
        args: &[Value],
    ) -> Result<Option<(Telescope, Vec<Binder>)>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let Some(decl) = signature.type_con(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        let [only] = decl.ctors.as_slice() else {
            return Ok(None);
        };
        let Some(ctor) = signature.ctor(*only) else {
            return Err(self.refuse(Why::Malformed));
        };
        let params = store.telescope_len(decl.params) as usize;
        if !ctor.result_indices.is_empty() || args.len() != params {
            return Ok(None);
        }
        let Some(list) = store.telescope(ctor.fields) else {
            return Err(self.refuse(Why::Malformed));
        };
        let telescope = Telescope {
            env: crate::value::Env::new().extend(args),
            id: ctor.fields,
            rest: None,
            implicit_first: false,
        };
        Ok(Some((telescope, list.to_vec())))
    }

    // ---- the formula of a former ----------------------------------------

    /// The formula of the former `id`, from the kernel's store of them or
    /// computed now. A former whose formula is being computed counts `0`
    /// where it occurs again: the class of a recursive type starts at `0` and
    /// is raised by its fields (`lang.md` 2.4).
    fn formula(&mut self, id: TypeConId) -> Result<Formula, Refusal> {
        if let Some(formula) = self.kernel.formulas.get(&id) {
            return Ok(formula.clone());
        }
        if let Some(at) = self.in_progress.iter().position(|other| *other == id) {
            self.touched = Some(self.touched.map_or(at, |first| first.min(at)));
            return Ok(Formula::Constant(Class4::Zero));
        }
        let Some(decl) = self.kernel.signature.type_con(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        if let Some(class) = decl.class {
            return Ok(Formula::Constant(Class4::of(class)));
        }
        let (params, ctors) = (decl.params, decl.ctors.clone());
        let own = self.in_progress.len();
        let outer_touched = self.touched.take();
        self.in_progress.push(id);
        let computed = self.formula_of_ctors(params, &ctors);
        self.in_progress.pop();
        let touched = self.touched.take();
        // A formula that read a former further out than this one read it at
        // `0` before that former was known, so it is kept for this question
        // only; the outer one is told.
        let reached_out = touched.filter(|first| *first < own);
        self.touched = match (outer_touched, reached_out) {
            (Some(one), Some(other)) => Some(one.min(other)),
            (one, other) => one.or(other),
        };
        let formula = computed?;
        if reached_out.is_none() {
            self.kernel.formulas.insert(id, formula.clone());
        }
        Ok(formula)
    }

    fn formula_of_ctors(
        &mut self,
        params: lus_core::ids::TelescopeId,
        ctors: &[lus_core::ids::CtorId],
    ) -> Result<Formula, Refusal> {
        let telescope = Telescope::of_term(crate::value::Env::new(), params);
        let (cx, vars) = open_binders(self.kernel, &Context::new(), &telescope)?;
        let count = vars.len();
        let mut parts = Vec::new();
        for &ctor in ctors {
            let store = self.kernel.store;
            let Some(fields) = self
                .kernel
                .signature
                .ctor(ctor)
                .and_then(|decl| store.telescope(decl.fields))
                .map(<[Binder]>::to_vec)
            else {
                return Err(self.refuse(Why::Malformed));
            };
            let mut inner = cx.clone();
            let mut values = vars.clone();
            for binder in &fields {
                let ty = crate::eval::eval(
                    self.kernel,
                    &crate::value::Env::new().extend(&values),
                    binder.ty,
                )?;
                let part = match binder.written {
                    Written::Tracked => unreachable!("the kernel does not read `tracked`"),
                    Written::Ghost => Formula::Constant(Class4::Zero),
                    Written::Once => Formula::Constant(Class4::One),
                    Written::None => self.formula_of(&inner, &ty, count)?,
                };
                parts.push(part);
                values.push(Value::var(inner.depth()));
                inner = inner.push(Local {
                    ty,
                    definition: None,
                });
            }
        }
        Ok(simplify(Formula::Max(parts)))
    }

    /// The formula of the type `ty` of a field, under the `params` first
    /// locals of `cx`, which are the parameters of the former.
    fn formula_of(&mut self, cx: &Context, ty: &Value, params: usize) -> Result<Formula, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let formula = self.formula_of_type(cx, ty, params);
        leave(self.kernel);
        formula
    }

    fn formula_of_type(
        &mut self,
        cx: &Context,
        ty: &Value,
        params: usize,
    ) -> Result<Formula, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        let builtins = *self.kernel.signature.builtins();
        let param = |lvl: Lvl| (lvl.0 as usize) < params;
        match ty.kind() {
            ValueKind::Var(lvl, spine) if spine.is_empty() && param(*lvl) => {
                // A parameter of `0 Type` or `* Type` is that class at every
                // instance; any other is the class of its argument.
                let sort = cx.at_level(*lvl).map(|local| local.ty.clone());
                if let Some(sort) = sort {
                    match whnf(self.kernel, &sort)?.kind() {
                        ValueKind::Sort(_, SortClass::Zero) => {
                            return Ok(Formula::Constant(Class4::Zero));
                        }
                        ValueKind::Sort(_, SortClass::Many) => {
                            return Ok(Formula::Constant(Class4::Many));
                        }
                        _ => {}
                    }
                }
                Ok(Formula::Param(lvl.0 as usize))
            }
            ValueKind::TypeCon(id, args) => {
                let inner = self.formula(*id)?;
                self.substitute(cx, &inner, args, params)
            }
            ValueKind::Pi(telescope, closure, PiClass::Computed) => {
                let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
                let result = open(self.kernel, closure, &vars, Origin::CHECKER)?;
                let result = self.formula_of(&inner, &result, params)?;
                Ok(simplify(Formula::Runs(Box::new(result))))
            }
            ValueKind::TupleTy(telescope, None) => {
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                let mut parts = Vec::with_capacity(list.len());
                for binder in &list {
                    let field = binder_type(self.kernel, telescope, binder, &vars)?;
                    parts.push(match binder.written {
                        Written::Tracked => unreachable!("the kernel does not read `tracked`"),
                        Written::Ghost => Formula::Constant(Class4::Zero),
                        Written::Once => Formula::Constant(Class4::One),
                        Written::None => self.formula_of(&inner, &field, params)?,
                    });
                    vars.push(Value::var(inner.depth()));
                    inner = inner.push(Local {
                        ty: field,
                        definition: None,
                    });
                }
                Ok(simplify(Formula::Max(parts)))
            }
            // An array is as its element is at every instance, but for the
            // empty one.
            ValueKind::Array(elem, len) => {
                let len = whnf(self.kernel, len)?;
                if matches!(len.kind(), ValueKind::Nat(zero) if *zero == num_bigint::BigUint::ZERO)
                {
                    return Ok(Formula::Constant(Class4::Many));
                }
                self.formula_of(cx, elem, params)
            }
            ValueKind::Global(id, spine) if Some(*id) == builtins.ptr => {
                if let [Elim::App(args)] = spine.as_slice()
                    && let (Some(item), Some(region)) = (args.first(), args.get(1))
                {
                    let region = whnf(self.kernel, region)?;
                    if let ValueKind::Var(lvl, inner) = region.kind()
                        && inner.is_empty()
                        && param(*lvl)
                    {
                        let item = self.formula_of(cx, item, params)?;
                        return Ok(Formula::Region {
                            region: lvl.0 as usize,
                            item: Box::new(item),
                        });
                    }
                }
                Ok(Formula::Constant(self.class_of(cx, &ty)?))
            }
            _ => Ok(Formula::Constant(self.class_of(cx, &ty)?)),
        }
    }

    /// The formula of an inner former's instance, `inner` at `args`, as a
    /// formula over the `params` parameters of the outer one.
    fn substitute(
        &mut self,
        cx: &Context,
        inner: &Formula,
        args: &[Value],
        params: usize,
    ) -> Result<Formula, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let formula = self.substitute_in(cx, inner, args, params);
        leave(self.kernel);
        formula
    }

    fn substitute_in(
        &mut self,
        cx: &Context,
        inner: &Formula,
        args: &[Value],
        params: usize,
    ) -> Result<Formula, Refusal> {
        Ok(match inner {
            Formula::Constant(class) => Formula::Constant(*class),
            Formula::Param(at) => match args.get(*at) {
                Some(arg) => self.formula_of(cx, arg, params)?,
                None => return Err(self.refuse(Why::Malformed)),
            },
            Formula::Max(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for part in parts {
                    out.push(self.substitute(cx, part, args, params)?);
                }
                simplify(Formula::Max(out))
            }
            Formula::Runs(result) => simplify(Formula::Runs(Box::new(
                self.substitute(cx, result, args, params)?,
            ))),
            Formula::Region { region: at, item } => {
                let Some(region) = args.get(*at) else {
                    return Err(self.refuse(Why::Malformed));
                };
                let region = whnf(self.kernel, region)?;
                match region.kind() {
                    ValueKind::Var(lvl, spine) if spine.is_empty() && (lvl.0 as usize) < params => {
                        let item = self.substitute(cx, item, args, params)?;
                        Formula::Region {
                            region: lvl.0 as usize,
                            item: Box::new(item),
                        }
                    }
                    _ if self.is_static(&region)? => {
                        let item = self.substitute(cx, item, args, params)?;
                        simplify(Formula::Static(Box::new(item)))
                    }
                    _ => Formula::Constant(Class4::One),
                }
            }
            Formula::Static(item) => simplify(Formula::Static(Box::new(
                self.substitute(cx, item, args, params)?,
            ))),
        })
    }

    /// The class a formula gives at the arguments `args`, which stand in `cx`.
    fn evaluate(
        &mut self,
        cx: &Context,
        formula: &Formula,
        args: &[Value],
    ) -> Result<Class4, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let class = self.evaluate_at(cx, formula, args);
        leave(self.kernel);
        class
    }

    fn evaluate_at(
        &mut self,
        cx: &Context,
        formula: &Formula,
        args: &[Value],
    ) -> Result<Class4, Refusal> {
        match formula {
            Formula::Constant(class) => Ok(*class),
            Formula::Param(at) => match args.get(*at) {
                Some(arg) => self.class_of(cx, arg),
                None => Err(self.refuse(Why::Malformed)),
            },
            Formula::Max(parts) => {
                let mut class = Class4::Zero;
                for part in parts {
                    class = class.join(self.evaluate(cx, part, args)?);
                }
                Ok(class)
            }
            Formula::Runs(result) => Ok(match self.evaluate(cx, result, args)? {
                Class4::Zero => Class4::Zero,
                _ => Class4::Many,
            }),
            Formula::Region { region: at, item } => match args.get(*at) {
                Some(region) if self.is_static(region)? => {
                    let item = self.evaluate(cx, item, args)?;
                    self.copied_through_static(item)
                }
                Some(_) => Ok(Class4::One),
                None => Err(self.refuse(Why::Malformed)),
            },
            Formula::Static(item) => {
                let item = self.evaluate(cx, item, args)?;
                self.copied_through_static(item)
            }
        }
    }
}

/// The same formula with its constant parts folded, so that a former whose
/// class no argument changes is one constant.
fn simplify(formula: Formula) -> Formula {
    match formula {
        Formula::Max(parts) => {
            let mut constant = Class4::Zero;
            let mut rest = Vec::new();
            for part in parts.into_iter().map(simplify) {
                match part {
                    Formula::Constant(class) => constant = constant.join(class),
                    Formula::Max(inner) => rest.extend(inner),
                    other => rest.push(other),
                }
            }
            if rest.is_empty() || constant == Class4::One {
                return Formula::Constant(constant);
            }
            if constant != Class4::Zero {
                rest.push(Formula::Constant(constant));
            }
            match <[Formula; 1]>::try_from(rest) {
                Ok([only]) => only,
                Err(rest) => Formula::Max(rest),
            }
        }
        Formula::Runs(result) => match simplify(*result) {
            Formula::Constant(Class4::Zero) => Formula::Constant(Class4::Zero),
            Formula::Constant(_) => Formula::Constant(Class4::Many),
            other => Formula::Runs(Box::new(other)),
        },
        // A content known to be copyable leaves nothing to check at the
        // instance; any other is checked, and refused, where it is evaluated.
        Formula::Static(item) => match simplify(*item) {
            Formula::Constant(Class4::Many) => Formula::Constant(Class4::Many),
            other => Formula::Static(Box::new(other)),
        },
        Formula::Region { region, item } => Formula::Region {
            region,
            item: Box::new(simplify(*item)),
        },
        other => other,
    }
}

/// The formulas of the formers asked about so far, by former.
pub type Formulas = BTreeMap<TypeConId, Formula>;

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Class4; 4] = [Class4::Zero, Class4::One, Class4::Many, Class4::Unknown];

    #[test]
    fn one_is_the_largest_class_and_a_class_not_known_comes_next() {
        use Class4::{Many, One, Unknown, Zero};
        for class in ALL {
            assert_eq!(class.join(class), class);
            assert_eq!(class.join(Zero), class);
            assert_eq!(class.join(One), One);
            for other in ALL {
                assert_eq!(class.join(other), other.join(class));
            }
        }
        // `*` and a class not known make one that may be `1` or `*`.
        assert_eq!(Many.join(Unknown), Unknown);
    }

    #[test]
    fn a_class_not_known_counts_as_owned() {
        assert_eq!(Class4::Unknown.counted(), Class::One);
        assert_eq!(Class4::Zero.counted(), Class::Zero);
        assert_eq!(Class4::Many.counted(), Class::Many);
    }

    #[test]
    fn a_marked_type_holds_the_types_its_mark_names() {
        use Class4::{Many, One, Unknown, Zero};
        let fits_all = |sort| ALL.iter().filter(|class| fits(**class, sort)).count();
        assert_eq!(fits_all(SortClass::Any), 4);
        assert!(fits(Zero, SortClass::Zero) && !fits(Many, SortClass::Zero));
        // A copyable value may be used once, so `1 Type` holds `*` types.
        assert!(fits(One, SortClass::One) && fits(Many, SortClass::One));
        // Everything fits `1 Type` but a ghost: a class not known fits it,
        // and bare `Type`, and nothing else.
        assert!(!fits(Zero, SortClass::One) && fits(Unknown, SortClass::One));
        assert!(!fits(Unknown, SortClass::Zero));
        assert!(fits(Many, SortClass::Many) && !fits(One, SortClass::Many));
        assert!(!fits(Unknown, SortClass::Many));
    }

    #[test]
    fn a_formula_folds_its_constants() {
        let max = Formula::Max(vec![
            Formula::Constant(Class4::Many),
            Formula::Param(0),
            Formula::Constant(Class4::Zero),
        ]);
        match simplify(max) {
            Formula::Max(parts) => assert_eq!(parts.len(), 2),
            other => panic!("the parameter stays: {other:?}"),
        }
        let owned = Formula::Max(vec![Formula::Param(0), Formula::Constant(Class4::One)]);
        assert!(matches!(simplify(owned), Formula::Constant(Class4::One)));
        let lemma = Formula::Runs(Box::new(Formula::Constant(Class4::Zero)));
        assert!(matches!(simplify(lemma), Formula::Constant(Class4::Zero)));
        let code = Formula::Runs(Box::new(Formula::Constant(Class4::One)));
        assert!(matches!(simplify(code), Formula::Constant(Class4::Many)));
    }
}

/// One test for each rule of the class of a type, on types built by hand.
#[cfg(test)]
mod rules {
    use super::*;

    use lus_core::check::CheckInfo;
    use lus_core::ids::{GlobalId, TermId};
    use lus_core::signature::GlobalKind;
    use lus_core::term::Unfold;
    use lus_core::testing::Builder;

    use crate::eval::eval;
    use crate::value::Env;

    /// The declarations the rules speak of.
    struct Fx {
        b: Builder,
        u64: GlobalId,
        token: GlobalId,
        ptr: GlobalId,
        static_region: GlobalId,
        heap: GlobalId,
        nat: TypeConId,
        zero: lus_core::ids::CtorId,
        succ: lus_core::ids::CtorId,
        option: TypeConId,
    }

    impl Fx {
        fn new() -> Fx {
            let mut b = Builder::new();
            // extern u64: * Type; extern Token: 1 Type;
            let sort = b.sort_of(SortClass::Many);
            let u64 = declare(&mut b, "u64", sort);
            let sort = b.sort_of(SortClass::One);
            let token = declare(&mut b, "Token", sort);
            // extern Region: 0 Type; extern static: Region; extern heap: Region;
            let sort = b.sort_of(SortClass::Zero);
            let region = declare(&mut b, "Region", sort);
            let region_ty = b.global(region);
            let static_region = declare(&mut b, "static", region_ty);
            let heap = declare(&mut b, "heap", region_ty);
            // extern Ptr: function (T: 1 Type, id: Region) -> 1 Type;
            let sort = b.sort_of(SortClass::One);
            let t = b.erased("T", sort);
            let id = b.erased("id", region_ty);
            let sort = b.sort_of(SortClass::One);
            let ptr_ty = b.pi(&[t, id], sort);
            let ptr = declare(&mut b, "Ptr", ptr_ty);
            // Nat = type Nat { zero; succ(pred: Nat); };
            let nat = b.declare_type("Nat", &[], &[]);
            let zero = b.declare_ctor(nat, "zero", &[], &[]);
            let nat_ty = b.type_con(nat);
            let pred = b.written(Written::None, "pred", nat_ty);
            let succ = b.declare_ctor(nat, "succ", &[pred], &[]);
            // Option = type (T: Type) { none; some(value: T); };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let option = b.declare_type("Option", &[t], &[]);
            let _ = b.declare_ctor(option, "none", &[], &[]);
            let t_in_value = b.var(0);
            let value = b.written(Written::None, "value", t_in_value);
            let _ = b.declare_ctor(option, "some", &[value], &[]);
            let builtins = b.signature.builtins_mut();
            builtins.u64_type = Some(u64);
            builtins.ptr = Some(ptr);
            builtins.static_region = Some(static_region);
            builtins.heap = Some(heap);
            Fx {
                b,
                u64,
                token,
                ptr,
                static_region,
                heap,
                nat,
                zero,
                succ,
                option,
            }
        }

        fn u64_ty(&mut self) -> TermId {
            self.b.global(self.u64)
        }

        fn token_ty(&mut self) -> TermId {
            self.b.global(self.token)
        }

        fn option_of(&mut self, inner: TermId) -> TermId {
            let head = self.b.type_con(self.option);
            self.b.app(head, &[inner])
        }

        /// The class of the closed type `ty`.
        fn class(&self, ty: TermId) -> Class4 {
            self.class_under(&[], ty)
        }

        /// The class of `ty` under locals of the types `scope`, the first
        /// bound first, each under the ones before it.
        fn class_under(&self, scope: &[TermId], ty: TermId) -> Class4 {
            let info = CheckInfo::default();
            let mut kernel = Kernel::new(&self.b.store, &self.b.signature, &info);
            let mut cx = Context::new();
            let answer = (|| {
                for &local in scope {
                    let local = eval(&mut kernel, cx.env(), local)?;
                    cx = cx.push(Local {
                        ty: local,
                        definition: None,
                    });
                }
                let ty = eval(&mut kernel, cx.env(), ty)?;
                class_of(&mut kernel, &cx, &ty)
            })();
            match answer {
                Ok(class) => class,
                Err(refusal) => panic!("the class refused with {refusal:?}"),
            }
        }
    }

    fn declare(b: &mut Builder, name: &str, ty: TermId) -> GlobalId {
        b.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Extern)
    }

    #[test]
    fn a_type_is_erased() {
        let mut fx = Fx::new();
        let sort = fx.b.sort_of(SortClass::Many);
        assert_eq!(fx.class(sort), Class4::Zero);
    }

    #[test]
    fn a_function_type_is_a_lemma_or_a_code_address() {
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        let x = fx.b.written(Written::None, "x", u64);
        let code = fx.b.pi(&[x], u64);
        assert_eq!(fx.class(code), Class4::Many);
        // A result that is a type or of class `0` makes a family or a lemma.
        let sort = fx.b.sort();
        let family = fx.b.pi(&[x], sort);
        assert_eq!(fx.class(family), Class4::Zero);
        let nat = fx.b.type_con(fx.nat);
        let lemma = fx.b.pi(&[x], nat);
        assert_eq!(fx.class(lemma), Class4::Zero);
        // An owned result is still a code address, copied.
        let token = fx.token_ty();
        let maker = fx.b.pi(&[x], token);
        assert_eq!(fx.class(maker), Class4::Many);
        // What is written decides.
        let zero = fx.b.pi_of(&[x], u64, PiClass::Zero);
        assert_eq!(fx.class(zero), Class4::Zero);
        let runs = fx.b.pi_of(&[x], nat, PiClass::Runs);
        assert_eq!(fx.class(runs), Class4::Many);
    }

    #[test]
    fn a_function_whose_result_is_a_variable_is_a_code_address() {
        // `function (T: * Type, x: T) -> T` and the same over `T: Type`: the
        // result is a variable, and the function type is `*` whatever its
        // class.
        for sort in [SortClass::Many, SortClass::Any] {
            let mut fx = Fx::new();
            let sort = fx.b.sort_of(sort);
            let t = fx.b.erased("T", sort);
            let t_in_x = fx.b.var(0);
            let x = fx.b.written(Written::None, "x", t_in_x);
            let result = fx.b.var(1);
            let generic = fx.b.pi(&[t, x], result);
            assert_eq!(fx.class(generic), Class4::Many);
        }
    }

    #[test]
    fn a_tuple_type_is_its_largest_field_or_what_is_written() {
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        let token = fx.token_ty();
        let word = fx.b.written(Written::None, "a", u64);
        let owned = fx.b.written(Written::None, "b", token);
        let ghost = fx.b.written(Written::Ghost, "b", token);
        let once = fx.b.written(Written::Once, "a", u64);
        let mixed = fx.b.tuple_ty(&[word, owned]);
        assert_eq!(fx.class(mixed), Class4::One);
        let copied = fx.b.tuple_ty(&[word, ghost]);
        assert_eq!(fx.class(copied), Class4::Many);
        let used_once = fx.b.tuple_ty(&[once]);
        assert_eq!(fx.class(used_once), Class4::One);
        let empty = fx.b.tuple_ty(&[]);
        assert_eq!(fx.class(empty), Class4::Zero);
        let written = fx.b.tuple_ty_of(&[word, owned], Some(Class::Zero));
        assert_eq!(fx.class(written), Class4::Zero);
    }

    #[test]
    fn a_declared_type_has_the_class_of_its_sort() {
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        assert_eq!(fx.class(u64), Class4::Many);
        let token = fx.token_ty();
        assert_eq!(fx.class(token), Class4::One);
        // Bare `Type` in a declaration does not say it.
        let sort = fx.b.sort();
        let bare = declare(&mut fx.b, "Bare", sort);
        let bare = fx.b.global(bare);
        assert_eq!(fx.class(bare), Class4::Unknown);
        // A declared former has the class of the sort its type ends in.
        let sort = fx.b.sort();
        let t = fx.b.erased("T", sort);
        let sort = fx.b.sort_of(SortClass::Zero);
        let family_ty = fx.b.pi(&[t], sort);
        let family = declare(&mut fx.b, "NoSize", family_ty);
        let applied = {
            let head = fx.b.global(family);
            let u64 = fx.u64_ty();
            fx.b.app(head, &[u64])
        };
        assert_eq!(fx.class(applied), Class4::Zero);
    }

    #[test]
    fn a_pointer_into_static_memory_is_copied() {
        let mut fx = Fx::new();
        let pointer = |fx: &mut Fx, region: GlobalId| {
            let head = fx.b.global(fx.ptr);
            let u64 = fx.u64_ty();
            let region = fx.b.global(region);
            fx.b.app(head, &[u64, region])
        };
        let (static_region, heap) = (fx.static_region, fx.heap);
        let into_static = pointer(&mut fx, static_region);
        assert_eq!(fx.class(into_static), Class4::Many);
        let into_heap = pointer(&mut fx, heap);
        assert_eq!(fx.class(into_heap), Class4::One);
    }

    #[test]
    fn a_pointer_into_static_memory_needs_a_copyable_content() {
        // `Ptr(Token, static)` is refused, directly and as the field of
        // `Holder = type (T: 1 Type, id: Region) { hold(p: Ptr(T, id)) }` at
        // those arguments (`lang.md` 2.10).
        let mut fx = Fx::new();
        let sort = fx.b.sort_of(SortClass::One);
        let t = fx.b.erased("T", sort);
        // `Region`, the declared type of `static`.
        let Some(region) = fx.b.signature.global(fx.static_region).map(|decl| decl.ty) else {
            panic!("`static` is not declared");
        };
        let id = fx.b.erased("id", region);
        let holder = fx.b.declare_type("Holder", &[t, id], &[]);
        let head = fx.b.global(fx.ptr);
        let t_in_p = fx.b.var(1);
        let id_in_p = fx.b.var(0);
        let pointer = fx.b.app(head, &[t_in_p, id_in_p]);
        let p = fx.b.written(Written::None, "p", pointer);
        let _ = fx.b.declare_ctor(holder, "hold", &[p], &[]);
        let answer = |fx: &mut Fx, owned: bool, region: GlobalId| {
            let content = if owned { fx.token_ty() } else { fx.u64_ty() };
            let place = fx.b.global(region);
            let head = fx.b.type_con(holder);
            let held = fx.b.app(head, &[content, place]);
            let head = fx.b.global(fx.ptr);
            let content = if owned { fx.token_ty() } else { fx.u64_ty() };
            let place = fx.b.global(region);
            let direct = fx.b.app(head, &[content, place]);
            let info = CheckInfo::default();
            let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
            let mut class = |ty: TermId| {
                eval(&mut kernel, &Env::new(), ty)
                    .and_then(|ty| class_of(&mut kernel, &Context::new(), &ty))
                    .map_err(|refusal| refusal.why)
            };
            (class(held), class(direct))
        };
        let (static_region, heap) = (fx.static_region, fx.heap);
        let copied = Ok(Class4::Many);
        assert_eq!(answer(&mut fx, false, static_region), (copied, copied));
        let refused = Err(Why::Class);
        assert_eq!(answer(&mut fx, true, static_region), (refused, refused));
        let owned = Ok(Class4::One);
        assert_eq!(answer(&mut fx, true, heap), (owned, owned));
    }

    #[test]
    fn a_type_has_the_class_of_its_fields_at_its_arguments() {
        let mut fx = Fx::new();
        let nat = fx.b.type_con(fx.nat);
        // `Nat` is raised by its fields from `0`, and `pred` is a `Nat`.
        assert_eq!(fx.class(nat), Class4::Zero);
        let u64 = fx.u64_ty();
        let of_word = fx.option_of(u64);
        assert_eq!(fx.class(of_word), Class4::Many);
        let token = fx.token_ty();
        let of_token = fx.option_of(token);
        assert_eq!(fx.class(of_token), Class4::One);
        let nat = fx.b.type_con(fx.nat);
        let of_nat = fx.option_of(nat);
        assert_eq!(fx.class(of_nat), Class4::Zero);
        // Through another former: `Option(Option(Token))`.
        let token = fx.token_ty();
        let inner = fx.option_of(token);
        let nested = fx.option_of(inner);
        assert_eq!(fx.class(nested), Class4::One);
        // A variable of bare `Type` is not known, and neither is its option.
        let sort = fx.b.sort();
        let variable = fx.b.var(0);
        let of_variable = fx.option_of(variable);
        assert_eq!(fx.class_under(&[sort], of_variable), Class4::Unknown);
    }

    #[test]
    fn a_class_written_before_type_is_the_class() {
        let mut fx = Fx::new();
        let token = fx.token_ty();
        let field = fx.b.written(Written::None, "t", token);
        let specification = fx.b.declare_type_of("Spec", &[], &[], Some(Class::Zero));
        let _ = fx.b.declare_ctor(specification, "spec", &[field], &[]);
        let specification = fx.b.type_con(specification);
        assert_eq!(fx.class(specification), Class4::Zero);
        let tag = fx.b.declare_type_of("Tag", &[], &[], Some(Class::Many));
        let _ = fx.b.declare_ctor(tag, "tag", &[], &[]);
        let tag = fx.b.type_con(tag);
        assert_eq!(fx.class(tag), Class4::Many);
    }

    #[test]
    fn two_types_that_hold_each_other_have_one_class() {
        // `A = type { a(x: B, t: Token) }`, `B = type { b(y: A) }`: both own a
        // token, whichever is asked first.
        for asked in [0usize, 1] {
            let mut fx = Fx::new();
            let first = fx.b.declare_type("A", &[], &[]);
            let second = fx.b.declare_type("B", &[], &[]);
            let second_ty = fx.b.type_con(second);
            let x = fx.b.written(Written::None, "x", second_ty);
            let token = fx.token_ty();
            let t = fx.b.written(Written::None, "t", token);
            let _ = fx.b.declare_ctor(first, "a", &[x, t], &[]);
            let first_ty = fx.b.type_con(first);
            let y = fx.b.written(Written::None, "y", first_ty);
            let _ = fx.b.declare_ctor(second, "b", &[y], &[]);
            let order = if asked == 0 {
                [first, second]
            } else {
                [second, first]
            };
            let info = CheckInfo::default();
            let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
            for former in order {
                let ty = Value::new(ValueKind::TypeCon(former, Vec::new()));
                let class = class_of(&mut kernel, &Context::new(), &ty);
                assert_eq!(class.ok(), Some(Class4::One), "{former:?}");
            }
        }
    }

    #[test]
    fn a_variable_has_the_class_of_the_sort_that_ends_its_type() {
        let mut fx = Fx::new();
        for (sort, class) in [
            (SortClass::Many, Class4::Many),
            (SortClass::One, Class4::One),
            (SortClass::Zero, Class4::Zero),
            (SortClass::Any, Class4::Unknown),
        ] {
            let sort = fx.b.sort_of(sort);
            let variable = fx.b.var(0);
            assert_eq!(fx.class_under(&[sort], variable), class);
        }
        // `less(a, b)` with `less: function (a: u64, b: u64) -> 0 Type`, and
        // the same with `-> Type`.
        for (sort, class) in [
            (SortClass::Zero, Class4::Zero),
            (SortClass::Any, Class4::Unknown),
        ] {
            let u64 = fx.u64_ty();
            let a = fx.b.written(Written::None, "a", u64);
            let b = fx.b.written(Written::None, "b", u64);
            let sort = fx.b.sort_of(sort);
            let relation = fx.b.pi(&[a, b], sort);
            let less = fx.b.var(0);
            let one = fx.b.u64_lit(1);
            let two = fx.b.u64_lit(2);
            let applied = fx.b.app(less, &[one, two]);
            assert_eq!(fx.class_under(&[relation], applied), class);
        }
    }

    #[test]
    fn a_type_stuck_on_a_match_is_owned() {
        // `pick = function (n: Nat) -> Type { match n { zero => u64, succ(p)
        // => u64 } }` at a variable `n` stays a `match` on `n`.
        let mut fx = Fx::new();
        let nat = fx.b.type_con(fx.nat);
        let n = fx.b.written(Written::None, "n", nat);
        let sort = fx.b.sort();
        let pick_ty = fx.b.pi(&[n], sort);
        let scrutinee = fx.b.var(0);
        let on_zero = fx.u64_ty();
        let on_succ = fx.u64_ty();
        let motive = fx.b.sort();
        let arms = [(fx.zero, on_zero), (fx.succ, on_succ)];
        let body = fx.b.match_on(scrutinee, fx.nat, motive, &arms);
        let pick_value = fx.b.lam(&[n], body);
        let pick = fx.b.define("pick", pick_ty, pick_value);
        let head = fx.b.global(pick);
        let variable = fx.b.var(0);
        let stuck = fx.b.app(head, &[variable]);
        assert_eq!(fx.class_under(&[nat], stuck), Class4::One);
    }

    #[test]
    fn a_copyable_type_over_an_owned_field_is_refused_and_over_a_ghost_passes() {
        let answer = |owned: bool| {
            let mut fx = Fx::new();
            let field_ty = if owned {
                fx.token_ty()
            } else {
                fx.b.type_con(fx.nat)
            };
            let field = fx.b.written(Written::None, "f", field_ty);
            let holder = fx.b.declare_type_of("Holder", &[], &[], Some(Class::Many));
            let _ = fx.b.declare_ctor(holder, "hold", &[field], &[]);
            let info = CheckInfo::default();
            let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
            check_declared(&mut kernel, holder).map_err(|refusal| refusal.why)
        };
        assert_eq!(answer(true), Err(Why::Class));
        // A field of class `0` is no runtime field: `* type` stands on a
        // type whose structural class is `0`, as `Dec` does.
        assert_eq!(answer(false), Ok(()));
    }

    #[test]
    fn a_type_nested_past_the_depth_limit_is_refused() {
        // `Option(Option(..(u64)))`, deeper than the kernel goes: the class
        // is read down the arguments, one step deeper each time.
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        let info = CheckInfo::default();
        let refused = lus_testkit::with_big_stack(|| {
            let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
            let mut ty = match eval(&mut kernel, &Env::new(), u64) {
                Ok(ty) => ty,
                Err(refusal) => panic!("u64 does not evaluate: {refusal:?}"),
            };
            for _ in 0..crate::eval::MAX_DEPTH {
                ty = Value::new(ValueKind::TypeCon(fx.option, vec![ty]));
            }
            class_of(&mut kernel, &Context::new(), &ty).map_err(|refusal| refusal.why)
        });
        assert_eq!(refused, Err(Why::Limit));
    }

    #[test]
    fn a_definition_is_erased_or_runs_by_its_type() {
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        let x = fx.b.written(Written::None, "x", u64);
        let nat = fx.b.type_con(fx.nat);
        let lemma = fx.b.pi(&[x], nat);
        let code = fx.b.pi(&[x], u64);
        let written = fx.b.pi_of(&[x], u64, PiClass::Zero);
        let curried = {
            let inner = fx.b.pi(&[x], nat);
            fx.b.pi(&[x], inner)
        };
        let sort = fx.b.sort();
        let t = fx.b.erased("T", sort);
        let result = fx.b.var(0);
        let open = fx.b.pi(&[t], result);
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
        let mut read = |ty: TermId| {
            eval(&mut kernel, &Env::new(), ty)
                .and_then(|ty| erased_by_type(&mut kernel, &ty))
                .ok()
                .flatten()
        };
        assert_eq!(read(lemma), Some(true));
        assert_eq!(read(code), Some(false));
        assert_eq!(read(written), Some(true));
        assert_eq!(read(curried), Some(true));
        // A bare variable result leaves it to the body.
        assert_eq!(read(open), None);
    }
}
