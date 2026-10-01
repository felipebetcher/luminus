//! The class of a type (`lang.md` 1.1, 1.3 rule 2, 1.4, 2.4, 2.5): whether a
//! value of it is in the program, and whether it is used once. Every type has
//! one, read off the type after substitution, and a variable is held at the
//! class of its type. The kernel reads it here on its own values, and counts
//! every use by it.
//!
//! A class is two answers, and each is yes, no, or not known. The four
//! classes of the language are the answers that are all known. `Unknown` and
//! `Absent` are the two the text gives a type whose class it does not fix: a
//! variable of bare `Type` or of `1 Type`, which counts as `1`, and a variable
//! of `tracked Type`, which counts as `tracked` (`lang.md` 1.3, rule 2).
//!
//! The kind of a function is read here too (`lang.md` 1.2, 2.5): erased,
//! tracked, or one that runs, off its function type.

use std::collections::BTreeMap;

use lus_core::check::Kind;
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Origin, TelescopeId, TypeConId};
use lus_core::term::{Binder, PiClass, SortClass, Written};

use crate::eval::{binder_type, binders, enter, leave, open, whnf};
use crate::typing::{Context, Local};
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The class of a type: one of the four classes, or one of the two answers of
/// a type whose class the text does not fix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class4 {
    /// `0`: a value of it never exists at runtime, and is not counted.
    Zero,
    /// `1`: a value of it is in the program and used exactly once.
    One,
    /// `*`: a value of it is in the program and used any number of times.
    Many,
    /// `tracked`: a value of it is used exactly once and is not in the
    /// program.
    Tracked,
    /// Not known: a variable of bare `Type` or of `1 Type`, or what is made
    /// of one. It counts as `1`.
    Unknown,
    /// Not known, and not in the program whatever it is: a variable of
    /// `tracked Type`, or what is made of ones and of facts. It counts as
    /// `tracked`.
    Absent,
}

/// One of the two answers of a class (`lang.md` 1.1), which a type variable
/// may leave open.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Answer {
    No,
    Maybe,
    Yes,
}

impl Class4 {
    /// The answer that is this class.
    pub fn of(class: Class) -> Class4 {
        match class {
            Class::Tracked => Class4::Tracked,
            Class::Zero => Class4::Zero,
            Class::One => Class4::One,
            Class::Many => Class4::Many,
        }
    }

    /// The two answers: whether a value is in the program, and whether it is
    /// used once.
    fn answers(self) -> (Answer, Answer) {
        match self {
            Class4::Zero => (Answer::No, Answer::No),
            Class4::One => (Answer::Yes, Answer::Yes),
            Class4::Many => (Answer::Yes, Answer::No),
            Class4::Tracked => (Answer::No, Answer::Yes),
            Class4::Unknown => (Answer::Maybe, Answer::Maybe),
            Class4::Absent => (Answer::No, Answer::Maybe),
        }
    }

    /// The class of two answers. Answers that leave something open and are
    /// not those of `Absent` are `Unknown`: every such class counts as `1`.
    fn of_answers(in_program: Answer, used_once: Answer) -> Class4 {
        match (in_program, used_once) {
            (Answer::Yes, Answer::Yes) => Class4::One,
            (Answer::Yes, Answer::No) => Class4::Many,
            (Answer::No, Answer::Yes) => Class4::Tracked,
            (Answer::No, Answer::No) => Class4::Zero,
            (Answer::No, Answer::Maybe) => Class4::Absent,
            _ => Class4::Unknown,
        }
    }

    /// The class of a whole made of two parts, answer by answer: it is in
    /// the program when a part is, and used once when a part is (`lang.md`
    /// 2.4). So `1` is above every class, and `*` beside `tracked` gives
    /// `1`. A part not known leaves its answer open.
    pub fn join(self, other: Class4) -> Class4 {
        let (in_program, used_once) = self.answers();
        let (other_in_program, other_used_once) = other.answers();
        Class4::of_answers(
            in_program.max(other_in_program),
            used_once.max(other_used_once),
        )
    }

    /// The class of a `type` whose fields give this one and that needs a
    /// tag: it is in the program when it is used once (`lang.md` 2.4, 3.3).
    pub fn tagged(self) -> Class4 {
        let (in_program, used_once) = self.answers();
        Class4::of_answers(in_program.max(used_once), used_once)
    }

    /// The class a use is counted at: what is not known counts as `1`, and
    /// as `tracked` when it is not in the program whatever it is (`lang.md`
    /// 1.3, rule 2).
    pub fn counted(self) -> Class {
        match self {
            Class4::Zero => Class::Zero,
            Class4::One | Class4::Unknown => Class::One,
            Class4::Many => Class::Many,
            Class4::Tracked | Class4::Absent => Class::Tracked,
        }
    }

    /// The class when it is known: the rules give it whatever the type
    /// variables stand for (`lang.md` 1.3, rule 2).
    pub fn known(self) -> Option<Class> {
        match self {
            Class4::Zero => Some(Class::Zero),
            Class4::One => Some(Class::One),
            Class4::Many => Some(Class::Many),
            Class4::Tracked => Some(Class::Tracked),
            Class4::Unknown | Class4::Absent => None,
        }
    }

    /// True when no value of the class is used once, whatever its type
    /// variables stand for.
    fn never_once(self) -> bool {
        self.answers().1 == Answer::No
    }
}

/// The class a field of class `field` is held at inside a value held at
/// `whole` (the table of `lang.md` 2.4). In a value in the program a field is
/// held at its own class. In a value held `tracked` nothing is in the
/// program: a `*` field is only mentioned, and a `1` field is held `tracked`
/// in its turn. Every field of an erased value is erased.
pub fn held(whole: Class, field: Class) -> Class {
    match (whole, field) {
        (Class::Zero, _) | (_, Class::Zero) => Class::Zero,
        (Class::One | Class::Many, field) => field,
        (Class::Tracked, Class::Many) => Class::Zero,
        (Class::Tracked, Class::One | Class::Tracked) => Class::Tracked,
    }
}

/// True when a type of class `class` is a member of `c Type` (`lang.md`
/// 1.3, rule 2): `* Type` holds the types of class `*`, `1 Type` those of
/// class `1` or `*`, `tracked Type` those of class `tracked` or `0`, `0 Type`
/// those of class `0`, and `Type` every type. A class not known is a member
/// by the class it counts as, and the type that stands for it is checked
/// where that type is given.
pub fn fits(class: Class4, sort: SortClass) -> bool {
    match sort {
        SortClass::Any => true,
        SortClass::Tracked => matches!(class, Class4::Tracked | Class4::Zero | Class4::Absent),
        SortClass::Zero => class == Class4::Zero,
        SortClass::One => matches!(class, Class4::One | Class4::Many | Class4::Unknown),
        SortClass::Many => class == Class4::Many,
    }
}

/// The class of a variable whose type ends in the sort `sort` (`lang.md`
/// 1.3, rule 2): `* Type` and `0 Type` say it, and the others leave it not
/// known, with what it counts as.
fn of_sort(sort: SortClass) -> Class4 {
    match sort {
        SortClass::Any | SortClass::One => Class4::Unknown,
        SortClass::Tracked => Class4::Absent,
        SortClass::Zero => Class4::Zero,
        SortClass::Many => Class4::Many,
    }
}

/// The class a declared type or former writes in the place of `Type`
/// (`lang.md` 1.3, rule 2): it states the class, and bare `Type` does not
/// say it.
fn of_declared_sort(sort: SortClass) -> Class4 {
    match sort {
        SortClass::Any => Class4::Unknown,
        SortClass::Tracked => Class4::Tracked,
        SortClass::Zero => Class4::Zero,
        SortClass::One => Class4::One,
        SortClass::Many => Class4::Many,
    }
}

/// The class a mark at the head of a binder's type states, when one is
/// written (`lang.md` 1.2).
fn of_written(written: Written) -> Option<Class4> {
    match written {
        Written::Tracked => Some(Class4::Tracked),
        Written::Ghost => Some(Class4::Zero),
        Written::Once => Some(Class4::One),
        Written::None => None,
    }
}

/// The class a binder whose type is `ty` is declared of, by its type and
/// what is written at the head of it (`lang.md` 1.2): `0 T` only mentions the
/// value, `tracked T` owns it out of the program, `1 T` uses it once, and
/// with nothing written the binder has the class of its type.
pub fn declared(
    kernel: &mut Kernel,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Class4, Refusal> {
    match of_written(written) {
        Some(class) => Ok(class),
        None => class_of(kernel, cx, ty),
    }
}

/// The class a binder whose type is `ty` counts at, under what is written at
/// the head of its type (`lang.md` 1.2): the class it is declared of, where
/// a class not known counts as rule 2 of 1.3 says.
pub fn counting(
    kernel: &mut Kernel,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Class, Refusal> {
    Ok(declared(kernel, cx, written, ty)?.counted())
}

/// The class a field of type `ty` is held at inside a value held at `whole`
/// (`lang.md` 2.4). Inside a value held `tracked` a field of a `0 type` has
/// the class its own fields give: the mark before `type` only sets the class
/// of a binder that writes nothing.
pub fn field_held(
    kernel: &mut Kernel,
    cx: &Context,
    whole: Class,
    written: Written,
    ty: &Value,
) -> Result<Class, Refusal> {
    let class = match of_written(written) {
        Some(class) => class,
        None if whole == Class::Tracked => class_held(kernel, cx, ty)?,
        None => class_of(kernel, cx, ty)?,
    };
    Ok(held(whole, class.counted()))
}

/// True when a binder or a result declared of class `class` makes what takes
/// or gives it act as a token does (`lang.md` 1.2, rule 6 of 1.3): its class
/// is known to be `1` or `tracked`. While the signature says that only
/// tokens act, a class `1` does not.
pub fn acts(kernel: &Kernel, class: Class4) -> bool {
    match class {
        Class4::Tracked => true,
        Class4::One => kernel.signature.resources_act(),
        Class4::Zero | Class4::Many | Class4::Unknown | Class4::Absent => false,
    }
}

/// Checks what is written at the head of a binder's type against the type
/// (`lang.md` 1.2). `1 T` fits a type of class `*`, or of a class not known
/// whose instance may be `*`. `tracked T` fits a type of class `1`, a `0
/// type` whose fields may be used once, and a type of a class not known; on
/// a type of class `*` it would have to be `0`, and on a type of class
/// `tracked` it says what the type says. `0 T` fits every type.
pub fn check_written(
    kernel: &mut Kernel,
    cx: &Context,
    written: Written,
    ty: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let fits = match written {
        Written::None | Written::Ghost => true,
        Written::Once => matches!(class_of(kernel, cx, ty)?, Class4::Many | Class4::Unknown),
        Written::Tracked => match class_of(kernel, cx, ty)? {
            Class4::One | Class4::Unknown | Class4::Absent => true,
            Class4::Many | Class4::Tracked => false,
            Class4::Zero => !class_held(kernel, cx, ty)?.never_once(),
        },
    };
    if fits {
        Ok(())
    } else {
        Err(kernel.refuse(at, Why::Class))
    }
}

/// The class of the type `ty`, whose variables are the locals of `cx`
/// (`lang.md` 1.3, rule 2).
pub fn class_of(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Class4, Refusal> {
    Walk::new(kernel, false).class_of(cx, ty)
}

/// The class of the type `ty` as a value held `tracked` reads it (`lang.md`
/// 2.4): a `0 type` in it has the class its fields give.
pub fn class_held(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Class4, Refusal> {
    Walk::new(kernel, true).class_of(cx, ty)
}

/// What the type of a definition says of its kind.
enum ByType {
    /// The type says it.
    Known(Kind),
    /// The class of what it gives is not known. `function` says whether the
    /// type is a function type.
    Open { function: bool },
}

/// Reads the kind off a definition's type (`lang.md` 1.2, 2.5). `0 function`
/// is erased and `tracked function` is tracked. A function type with a `mut`
/// parameter, or with a binder declared of a class known to be `1` or
/// `tracked`, runs. Any other is read down its chain of results: it is
/// erased when what it finally gives is of class `0` or is a type.
fn by_type(kernel: &mut Kernel, ty: &Value) -> Result<ByType, Refusal> {
    let mut walk = Walk::new(kernel, false);
    let mut cx = Context::new();
    let mut ty = ty.clone();
    let mut function = false;
    loop {
        let normal = whnf(walk.kernel, &ty)?;
        let ValueKind::Pi(telescope, closure, class) = normal.kind() else {
            return Ok(match walk.class_of(&cx, &normal)? {
                Class4::Zero => ByType::Known(Kind::Erased),
                Class4::One | Class4::Many | Class4::Tracked => ByType::Known(Kind::Runs),
                Class4::Unknown | Class4::Absent => ByType::Open { function },
            });
        };
        match class {
            PiClass::Zero => return Ok(ByType::Known(Kind::Erased)),
            // A function that gives a tracked function gives a value of
            // class `0`.
            PiClass::Tracked if function => return Ok(ByType::Known(Kind::Erased)),
            PiClass::Tracked => return Ok(ByType::Known(Kind::Tracked)),
            PiClass::Runs => return Ok(ByType::Known(Kind::Runs)),
            PiClass::Computed => {
                if crate::typing::lends_to_write(walk.kernel, telescope)?
                    || walk.takes_once(&cx, telescope)?
                {
                    return Ok(ByType::Known(Kind::Runs));
                }
            }
        }
        function = true;
        let (inner, vars) = open_binders(walk.kernel, &cx, telescope)?;
        ty = open(walk.kernel, closure, &vars, Origin::CHECKER)?;
        cx = inner;
    }
}

/// The kind a definition's type states (`lang.md` 1.2, 2.5): erased, tracked,
/// or one that runs. A function whose result is of a class not known runs:
/// such a result counts as `1`, and `0 function` is how that function is
/// erased. `None` for a type that is no function type and whose class is not
/// known.
pub fn kind_by_type(kernel: &mut Kernel, ty: &Value) -> Result<Option<Kind>, Refusal> {
    Ok(match by_type(kernel, ty)? {
        ByType::Known(kind) => Some(kind),
        ByType::Open { function: true } => Some(Kind::Runs),
        ByType::Open { function: false } => None,
    })
}

/// What a definition's type says of whether the definition is erased
/// (`lang.md` 1.2, 2.5): `Some(true)` when it is, `Some(false)` when it runs
/// or is tracked, and `None` when the class of what it finally gives is not
/// known.
pub fn erased_by_type(kernel: &mut Kernel, ty: &Value) -> Result<Option<bool>, Refusal> {
    Ok(match by_type(kernel, ty)? {
        ByType::Known(kind) => Some(kind == Kind::Erased),
        ByType::Open { .. } => None,
    })
}

/// The kind of the function type `ty`, whose variables are the locals of
/// `cx` (`lang.md` 1.2, 2.5); `None` when `ty` is no function type.
pub fn kind_of_function(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
) -> Result<Option<Kind>, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, class) = normal.kind() else {
        return Ok(None);
    };
    Walk::new(kernel, false)
        .pi_kind(cx, telescope, closure, *class)
        .map(Some)
}

/// True when the function type `ty`, written `0 function`, would be erased
/// with nothing written: the mark says what the result says already
/// (`lang.md` 1.2).
pub fn erased_unwritten(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, PiClass::Zero) = normal.kind() else {
        return Ok(false);
    };
    let kind = Walk::new(kernel, false).pi_kind(cx, telescope, closure, PiClass::Computed)?;
    Ok(kind == Kind::Erased)
}

/// True when a binder of the function type `ty`, or its result, is declared
/// of a class known to be `1` or `tracked` (rule 6 of `lang.md` 1.3): a
/// function of that type takes or gives a value used once. False for a type
/// that is no function type.
pub fn takes_or_gives_once(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
        return Ok(false);
    };
    let cx = Context::new();
    let mut walk = Walk::new(kernel, false);
    if walk.takes_once(&cx, telescope)? {
        return Ok(true);
    }
    let (inner, vars) = open_binders(walk.kernel, &cx, telescope)?;
    let result = open(walk.kernel, closure, &vars, Origin::CHECKER)?;
    let class = walk.class_of(&inner, &result)?;
    Ok(acts(walk.kernel, class))
}

/// True when a value of the type `ty` holds a code address: `ty` is a
/// function type that runs, or a tuple type, a `type` or an array with a
/// field in the program whose type holds one (`lang.md` 2.5, rule 6 of 1.3).
/// A type variable holds none.
pub fn holds_code(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<bool, Refusal> {
    let mut seen = Vec::new();
    Walk::new(kernel, false).holds_code(cx, ty, &mut seen)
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
/// (`lang.md` 2.4): `0 type`, `1 type` and `tracked type` are always
/// accepted, and `* type` is refused when a field is used once, or is of a
/// class not known, which counts as used once. A field of class `0` is no
/// field in the program, so a `* type` whose fields give the class `0` is
/// accepted.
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
    let telescope = Telescope::of_term(Env::new(), params);
    let (cx, vars) = open_binders(kernel, &Context::new(), &telescope)?;
    let count = vars.len();
    let mut walk = Walk::new(kernel, false);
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
            let env = Env::new().extend(&values);
            let ty = crate::eval::eval(walk.kernel, &env, binder.ty)?;
            let class = match of_written(binder.written) {
                Some(class) => class,
                None => {
                    let formula = walk.formula_of(&inner, &ty, count)?;
                    walk.evaluate(&inner, &formula, &vars)?
                }
            };
            if !class.never_once() {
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
    /// The join of these.
    Max(Vec<Formula>),
    /// A function type whose result has that class: `0` when the result is
    /// `0`, `*` otherwise (`lang.md` 2.5).
    Runs(Box<Formula>),
    /// A function type that runs when one of these binders is declared of a
    /// class known to be `1` or `tracked`, and has the class the last formula
    /// gives otherwise (`lang.md` 1.2).
    Takes(Vec<Formula>, Box<Formula>),
    /// The fields of that former, which has several constructors: the class
    /// they give, in the program when it is used once and the constructors
    /// need a tag at the instance (`lang.md` 2.4, 3.3).
    Former(TypeConId, Box<Formula>),
    /// The fields of a former whose constructors need a tag.
    Tagged(Box<Formula>),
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
    /// True when the question is asked of a field of a value held
    /// `tracked`: a `0 type` is then read by its fields (`lang.md` 2.4).
    through: bool,
    in_progress: Vec<TypeConId>,
    touched: Option<usize>,
}

impl<'k, 'a> Walk<'k, 'a> {
    fn new(kernel: &'k mut Kernel<'a>, through: bool) -> Self {
        Walk {
            kernel,
            through,
            in_progress: Vec::new(),
            touched: None,
        }
    }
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
            // A function value that runs is a code address, and copied; an
            // erased or a tracked one is a lemma, a family or a move of
            // tokens, and nothing of it is in the program (`lang.md` 2.5).
            ValueKind::Pi(telescope, closure, class) => {
                Ok(match self.pi_kind(cx, telescope, closure, *class)? {
                    Kind::Runs => Class4::Many,
                    Kind::Erased | Kind::Tracked => Class4::Zero,
                })
            }
            // A mark in front of a tuple type states another class, and the
            // only one it may state is `0` (`lang.md` 2.13): a tuple type
            // written `1` or `*` would count its fields at a class they do
            // not have.
            ValueKind::TupleTy(_, Some(Class::Zero)) if !self.through => Ok(Class4::Zero),
            ValueKind::TupleTy(_, Some(class)) if *class != Class::Zero => {
                Err(self.refuse(Why::Class))
            }
            ValueKind::TupleTy(telescope, _) => {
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
                    Some(Some(class)) if !self.reads_fields(class) => Ok(Class4::of(class)),
                    Some(_) => {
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
            // type: stuck, and what is not known counts as `1` (`lang.md`
            // 1.3, rule 2).
            ValueKind::Fix(..) | ValueKind::Decided(..) => Ok(Class4::Unknown),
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
            // A frame mark is a token: counted, and not in the program
            // (`lang.md` 2.10).
            ValueKind::Frame(_) => Ok(Class4::Tracked),
            ValueKind::Lent(..) | ValueKind::Place(_) | ValueKind::Memory(..) => {
                Err(self.refuse(Why::Malformed))
            }
            ValueKind::Lam(..)
            | ValueKind::Tuple(_)
            | ValueKind::Ctor(..)
            | ValueKind::Nat(_)
            | ValueKind::U64(_)
            | ValueKind::Str(_)
            | ValueKind::Part(..)
            | ValueKind::FieldAt(..)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_) => Err(self.refuse(Why::Malformed)),
        }
    }

    /// True when a `type` written with the class `class` is read by its
    /// fields all the same: a `0 type` inside a value held `tracked`
    /// (`lang.md` 2.4).
    fn reads_fields(&self, class: Class) -> bool {
        self.through && class == Class::Zero
    }

    /// The class a field or a binder is declared of in a whole, under what
    /// is written at the head of its type: a field written `0` adds nothing,
    /// and a copyable value used once is used once.
    fn field(&mut self, cx: &Context, binder: &Binder, ty: &Value) -> Result<Class4, Refusal> {
        match of_written(binder.written) {
            Some(class) => Ok(class),
            None => self.class_of(cx, ty),
        }
    }

    /// The kind of one function type (`lang.md` 1.2, 2.5): as the mark before
    /// `function` states it, and with none, erased when its result is of
    /// class `0` or is a type, it lends no cell to write, and no binder is
    /// declared of a class known to be `1` or `tracked`. A result of a class
    /// not known counts as `1`, so the function runs.
    fn pi_kind(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        closure: &Closure,
        class: PiClass,
    ) -> Result<Kind, Refusal> {
        match class {
            PiClass::Zero => Ok(Kind::Erased),
            PiClass::Tracked => Ok(Kind::Tracked),
            PiClass::Runs => Ok(Kind::Runs),
            PiClass::Computed => {
                // A function that writes a cell runs, whatever it gives.
                if crate::typing::lends_to_write(self.kernel, telescope)?
                    || self.takes_once(cx, telescope)?
                {
                    return Ok(Kind::Runs);
                }
                let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
                let result = open(self.kernel, closure, &vars, Origin::CHECKER)?;
                Ok(match self.class_of(&inner, &result)? {
                    Class4::Zero => Kind::Erased,
                    _ => Kind::Runs,
                })
            }
        }
    }

    /// True when a binder of the telescope is declared of a class known to
    /// be `1` or `tracked` (`lang.md` 1.2).
    fn takes_once(&mut self, cx: &Context, telescope: &Telescope) -> Result<bool, Refusal> {
        let list = binders(self.kernel, telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(self.kernel, telescope, binder, &vars)?;
            let class = self.field(&inner, binder, &ty)?;
            if acts(self.kernel, class) {
                return Ok(true);
            }
            vars.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Ok(false)
    }

    /// Whether a value of the type holds a code address, one step deeper.
    /// `seen` holds the formers being looked at: a type that holds itself
    /// adds nothing through that field.
    fn holds_code(
        &mut self,
        cx: &Context,
        ty: &Value,
        seen: &mut Vec<TypeConId>,
    ) -> Result<bool, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let found = self.holds_code_in(cx, ty, seen);
        leave(self.kernel);
        found
    }

    fn holds_code_in(
        &mut self,
        cx: &Context,
        ty: &Value,
        seen: &mut Vec<TypeConId>,
    ) -> Result<bool, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        match ty.kind() {
            ValueKind::Pi(telescope, closure, class) => {
                Ok(self.pi_kind(cx, telescope, closure, *class)? == Kind::Runs)
            }
            ValueKind::TupleTy(_, Some(Class::Zero)) => Ok(false),
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                for binder in &list {
                    let field = binder_type(self.kernel, telescope, binder, &vars)?;
                    if self.field_holds_code(&inner, binder, &field, seen)? {
                        return Ok(true);
                    }
                    vars.push(Value::var(inner.depth()));
                    inner = inner.push(Local {
                        ty: field,
                        definition: None,
                    });
                }
                Ok(false)
            }
            ValueKind::TypeCon(id, args) => {
                let store = self.kernel.store;
                let signature = self.kernel.signature;
                let Some(decl) = signature.type_con(*id) else {
                    return Err(self.refuse(Why::Malformed));
                };
                let absent = matches!(decl.class, Some(Class::Zero | Class::Tracked));
                if absent || seen.contains(id) {
                    return Ok(false);
                }
                let count = store.telescope_len(decl.params) as usize;
                let params: Vec<Value> = args.iter().take(count).cloned().collect();
                seen.push(*id);
                let mut found = false;
                for &ctor in &decl.ctors {
                    let Some(fields) = signature.ctor(ctor).map(|decl| decl.fields) else {
                        return Err(self.refuse(Why::Malformed));
                    };
                    let telescope = Telescope::of_term(Env::new().extend(&params), fields);
                    let list = binders(self.kernel, &telescope, Origin::CHECKER)?;
                    let mut inner = cx.clone();
                    let mut vars = Vec::with_capacity(list.len());
                    for binder in &list {
                        let field = binder_type(self.kernel, &telescope, binder, &vars)?;
                        if self.field_holds_code(&inner, binder, &field, seen)? {
                            found = true;
                            break;
                        }
                        vars.push(Value::var(inner.depth()));
                        inner = inner.push(Local {
                            ty: field,
                            definition: None,
                        });
                    }
                    if found {
                        break;
                    }
                }
                seen.pop();
                Ok(found)
            }
            ValueKind::Array(elem, _) => self.holds_code(cx, elem, seen),
            _ => Ok(false),
        }
    }

    /// Whether a field holds a code address: it is in the program and its
    /// type holds one.
    fn field_holds_code(
        &mut self,
        cx: &Context,
        binder: &Binder,
        ty: &Value,
        seen: &mut Vec<TypeConId>,
    ) -> Result<bool, Refusal> {
        if matches!(binder.written, Written::Ghost | Written::Tracked) {
            return Ok(false);
        }
        self.holds_code(cx, ty, seen)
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
            _ => Err(self.refuse(Why::Class)),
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

    /// A global that stays a head: a declared type or former has the class
    /// it writes in the place of `Type`, and a definition that does not
    /// reduce is stuck, and counts as `1` (`lang.md` 1.3, rule 2).
    fn global(&mut self, id: GlobalId, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(Why::Malformed));
        };
        if decl.body.is_some() {
            return Ok(Class4::Unknown);
        }
        let ty = crate::eval::eval(self.kernel, &Env::new(), decl.ty)?;
        let head = Value::new(ValueKind::Global(id, Vec::new()));
        // A projection of a declared value is read as a variable is: only
        // the declared type or former itself states its class.
        let states = spine.iter().all(|elim| matches!(elim, Elim::App(_)));
        self.ending_sort(&head, &ty, spine, states)
    }

    /// A variable at the head: the class of the sort its type ends in
    /// (`lang.md` 1.3, rule 2). A variable the context does not hold is not
    /// known.
    fn variable(&mut self, cx: &Context, lvl: Lvl, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(ty) = cx.at_level(lvl).map(|local| local.ty.clone()) else {
            return Ok(Class4::Unknown);
        };
        self.ending_sort(&Value::var(lvl), &ty, spine, false)
    }

    /// The class of the sort that the type `ty` of the head `head` ends in
    /// once the head is given the eliminations of `spine`. A call opens the
    /// function type, and a projection takes the type of that field of a
    /// tuple or a record: `ord.less(a, b)`, with `ord: Ord(T)`, is of the
    /// class of the sort `less` gives (`lang.md` 4.7). A `match` on the way
    /// is stuck, and not known; a type that ends in no sort is no type
    /// family, and what stands there is stuck too. `states` says that the
    /// head is a declaration, whose sort states the class: a variable's only
    /// says what it counts as.
    fn ending_sort(
        &mut self,
        head: &Value,
        ty: &Value,
        spine: &[Elim],
        states: bool,
    ) -> Result<Class4, Refusal> {
        let mut ty = ty.clone();
        let mut value = head.clone();
        for elim in spine {
            let normal = whnf(self.kernel, &ty)?;
            match elim {
                Elim::App(args) => {
                    let ValueKind::Pi(_, closure, _) = normal.kind() else {
                        return Ok(Class4::Unknown);
                    };
                    ty = open(self.kernel, closure, args, Origin::CHECKER)?;
                    value = crate::eval::apply(self.kernel, &value, args.clone(), Origin::CHECKER)?;
                }
                Elim::Proj(field) => {
                    let Some(field_ty) = self.field_type(&normal, &value, *field)? else {
                        return Ok(Class4::Unknown);
                    };
                    ty = field_ty;
                    value = crate::eval::project(self.kernel, &value, *field, Origin::CHECKER)?;
                }
                Elim::Match(..) => return Ok(Class4::Unknown),
            }
        }
        match whnf(self.kernel, &ty)?.kind() {
            ValueKind::Sort(_, sort) if states => Ok(of_declared_sort(*sort)),
            ValueKind::Sort(_, sort) => Ok(of_sort(*sort)),
            _ => Ok(Class4::Unknown),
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
            env: Env::new().extend(args),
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
        let key = (id, self.through);
        if let Some(formula) = self.kernel.formulas.get(&key) {
            return Ok(formula.clone());
        }
        if let Some(at) = self.in_progress.iter().position(|other| *other == id) {
            self.touched = Some(self.touched.map_or(at, |first| first.min(at)));
            return Ok(Formula::Constant(Class4::Zero));
        }
        let Some(decl) = self.kernel.signature.type_con(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        if let Some(class) = decl.class
            && !self.reads_fields(class)
        {
            return Ok(Formula::Constant(Class4::of(class)));
        }
        let (params, ctors) = (decl.params, decl.ctors.clone());
        let own = self.in_progress.len();
        let outer_touched = self.touched.take();
        self.in_progress.push(id);
        let computed = self.formula_of_ctors(id, params, &ctors);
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
            self.kernel.formulas.insert(key, formula.clone());
        }
        Ok(formula)
    }

    fn formula_of_ctors(
        &mut self,
        id: TypeConId,
        params: TelescopeId,
        ctors: &[CtorId],
    ) -> Result<Formula, Refusal> {
        let telescope = Telescope::of_term(Env::new(), params);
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
                let ty = crate::eval::eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
                let part = match of_written(binder.written) {
                    Some(class) => Formula::Constant(class),
                    None => self.formula_of(&inner, &ty, count)?,
                };
                parts.push(part);
                values.push(Value::var(inner.depth()));
                inner = inner.push(Local {
                    ty,
                    definition: None,
                });
            }
        }
        let fields = Formula::Max(parts);
        // Only several constructors can need a tag (`lang.md` 3.3).
        Ok(simplify(if ctors.len() > 1 {
            Formula::Former(id, Box::new(fields))
        } else {
            fields
        }))
    }

    /// True when the former `id` needs a tag at the parameters `params`: it
    /// has more than one constructor whose result types unify, with the
    /// fields of both as variables, and an equation left open counts as "may
    /// unify" (`lang.md` 3.3).
    fn needs_tag(&mut self, cx: &Context, id: TypeConId, args: &[Value]) -> Result<bool, Refusal> {
        let Some(decl) = self.kernel.signature.type_con(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        let ctors = decl.ctors.clone();
        let count = self.kernel.store.telescope_len(decl.params) as usize;
        let Some(params) = args.get(..count) else {
            return Err(self.refuse(Why::Malformed));
        };
        for (at, &first) in ctors.iter().enumerate() {
            for &second in ctors.iter().skip(at + 1) {
                if crate::size::may_unify(self.kernel, cx.depth(), params, first, second)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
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
                if crate::typing::lends_to_write(self.kernel, telescope)? {
                    return Ok(Formula::Constant(Class4::Many));
                }
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                let mut taken = Vec::with_capacity(list.len());
                for binder in &list {
                    let binder_ty = binder_type(self.kernel, telescope, binder, &vars)?;
                    taken.push(match of_written(binder.written) {
                        Some(class) => Formula::Constant(class),
                        None => self.formula_of(&inner, &binder_ty, params)?,
                    });
                    vars.push(Value::var(inner.depth()));
                    inner = inner.push(Local {
                        ty: binder_ty,
                        definition: None,
                    });
                }
                let result = open(self.kernel, closure, &vars, Origin::CHECKER)?;
                let result = self.formula_of(&inner, &result, params)?;
                Ok(simplify(Formula::Takes(
                    taken,
                    Box::new(Formula::Runs(Box::new(result))),
                )))
            }
            ValueKind::TupleTy(telescope, written)
                if written.is_none() || (self.through && *written == Some(Class::Zero)) =>
            {
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                let mut parts = Vec::with_capacity(list.len());
                for binder in &list {
                    let field = binder_type(self.kernel, telescope, binder, &vars)?;
                    parts.push(match of_written(binder.written) {
                        Some(class) => Formula::Constant(class),
                        None => self.formula_of(&inner, &field, params)?,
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
                simplify(Formula::Max(self.substitute_all(cx, parts, args, params)?))
            }
            Formula::Runs(result) => simplify(Formula::Runs(Box::new(
                self.substitute(cx, result, args, params)?,
            ))),
            Formula::Takes(taken, otherwise) => simplify(Formula::Takes(
                self.substitute_all(cx, taken, args, params)?,
                Box::new(self.substitute(cx, otherwise, args, params)?),
            )),
            // Whether the inner former needs a tag is asked at its arguments
            // as they stand here: a parameter of the outer one in them is a
            // variable, and an equation it leaves open counts as "may unify".
            Formula::Former(id, fields) => {
                let fields = self.substitute(cx, fields, args, params)?;
                if self.needs_tag(cx, *id, args)? {
                    simplify(Formula::Tagged(Box::new(fields)))
                } else {
                    fields
                }
            }
            Formula::Tagged(fields) => simplify(Formula::Tagged(Box::new(
                self.substitute(cx, fields, args, params)?,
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

    fn substitute_all(
        &mut self,
        cx: &Context,
        parts: &[Formula],
        args: &[Value],
        params: usize,
    ) -> Result<Vec<Formula>, Refusal> {
        let mut out = Vec::with_capacity(parts.len());
        for part in parts {
            out.push(self.substitute(cx, part, args, params)?);
        }
        Ok(out)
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
            Formula::Takes(taken, otherwise) => {
                for binder in taken {
                    let class = self.evaluate(cx, binder, args)?;
                    if acts(self.kernel, class) {
                        return Ok(Class4::Many);
                    }
                }
                self.evaluate(cx, otherwise, args)
            }
            Formula::Former(id, fields) => {
                let class = self.evaluate(cx, fields, args)?;
                if class.never_once() || !self.needs_tag(cx, *id, args)? {
                    return Ok(class);
                }
                Ok(class.tagged())
            }
            Formula::Tagged(fields) => Ok(self.evaluate(cx, fields, args)?.tagged()),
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
        // A binder of a class that never acts decides nothing. One of class
        // `1` or `tracked` is kept: whether it acts is the signature's to
        // say, where the formula is evaluated.
        Formula::Takes(taken, otherwise) => {
            let taken: Vec<Formula> = taken
                .into_iter()
                .map(simplify)
                .filter(|binder| {
                    !matches!(
                        binder,
                        Formula::Constant(
                            Class4::Zero | Class4::Many | Class4::Unknown | Class4::Absent
                        )
                    )
                })
                .collect();
            let otherwise = simplify(*otherwise);
            if taken.is_empty() {
                otherwise
            } else {
                Formula::Takes(taken, Box::new(otherwise))
            }
        }
        // A type that is never used once is as its fields say, tag or not.
        Formula::Former(id, fields) => match simplify(*fields) {
            Formula::Constant(class) if class.never_once() => Formula::Constant(class),
            other => Formula::Former(id, Box::new(other)),
        },
        Formula::Tagged(fields) => match simplify(*fields) {
            Formula::Constant(class) => Formula::Constant(class.tagged()),
            other => Formula::Tagged(Box::new(other)),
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

/// The formulas of the formers asked about so far, by former and by whether
/// a `0 type` is read by its fields, as inside a value held `tracked`.
pub type Formulas = BTreeMap<(TypeConId, bool), Formula>;

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Class4; 6] = [
        Class4::Zero,
        Class4::One,
        Class4::Many,
        Class4::Tracked,
        Class4::Unknown,
        Class4::Absent,
    ];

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
        // Bytes beside a token are in the program and used once.
        assert_eq!(Many.join(Class4::Tracked), One);
        // What is not in the program stays out of it beside a token or a
        // fact, and is in it beside bytes.
        assert_eq!(Class4::Absent.join(Class4::Tracked), Class4::Tracked);
        assert_eq!(Class4::Absent.join(Zero), Class4::Absent);
        assert_eq!(Class4::Absent.join(Many), Unknown);
    }

    /// The table of `lang.md` 2.4, row by row: the class a value is held at
    /// on the left, the class of the field across, as `*`, `1`, `tracked`,
    /// `0`.
    #[test]
    fn a_field_is_held_as_the_table_says() {
        use Class::{Many, One, Tracked, Zero};
        let table = [
            (One, [Many, One, Tracked, Zero]),
            (Many, [Many, One, Tracked, Zero]),
            (Tracked, [Zero, Tracked, Tracked, Zero]),
            (Zero, [Zero, Zero, Zero, Zero]),
        ];
        for (whole, row) in table {
            for (field, expected) in [Many, One, Tracked, Zero].into_iter().zip(row) {
                assert_eq!(held(whole, field), expected, "{field:?} in {whole:?}");
            }
        }
    }

    /// A type that is used once and needs a tag is in the program
    /// (`lang.md` 2.4, 3.3).
    #[test]
    fn a_tag_puts_what_is_used_once_in_the_program() {
        assert_eq!(Class4::Tracked.tagged(), Class4::One);
        assert_eq!(Class4::One.tagged(), Class4::One);
        assert_eq!(Class4::Absent.tagged(), Class4::Unknown);
        // A type that is not used once has no tag to put there.
        assert_eq!(Class4::Zero.tagged(), Class4::Zero);
        assert_eq!(Class4::Many.tagged(), Class4::Many);
    }

    #[test]
    fn a_class_not_known_counts_as_owned() {
        assert_eq!(Class4::Unknown.counted(), Class::One);
        assert_eq!(Class4::Zero.counted(), Class::Zero);
        assert_eq!(Class4::Many.counted(), Class::Many);
        assert_eq!(Class4::Tracked.counted(), Class::Tracked);
        // What is not in the program whatever it is counts as a token.
        assert_eq!(Class4::Absent.counted(), Class::Tracked);
        for class in ALL {
            let known = !matches!(class, Class4::Unknown | Class4::Absent);
            assert_eq!(class.known().is_some(), known, "{class:?}");
        }
    }

    #[test]
    fn a_marked_type_holds_the_types_its_mark_names() {
        use Class4::{Many, One, Unknown, Zero};
        let fits_all = |sort| ALL.iter().filter(|class| fits(**class, sort)).count();
        assert_eq!(fits_all(SortClass::Any), 6);
        assert!(fits(Zero, SortClass::Zero) && !fits(Many, SortClass::Zero));
        // A copyable value may be used once, so `1 Type` holds `*` types.
        assert!(fits(One, SortClass::One) && fits(Many, SortClass::One));
        // Everything fits `1 Type` but a ghost: a class not known fits it,
        // and bare `Type`, and nothing else.
        assert!(!fits(Zero, SortClass::One) && fits(Unknown, SortClass::One));
        assert!(!fits(Unknown, SortClass::Zero));
        assert!(fits(Many, SortClass::Many) && !fits(One, SortClass::Many));
        assert!(!fits(Unknown, SortClass::Many));
        // `tracked Type` holds the types that are not in the program.
        let absent = [Class4::Tracked, Zero, Class4::Absent];
        for class in ALL {
            assert_eq!(
                fits(class, SortClass::Tracked),
                absent.contains(&class),
                "{class:?}"
            );
        }
        assert!(!fits(Class4::Tracked, SortClass::One));
        assert!(!fits(Class4::Tracked, SortClass::Zero));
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
            (SortClass::One, Class4::Unknown),
            (SortClass::Tracked, Class4::Absent),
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
        assert_eq!(fx.class_under(&[nat], stuck), Class4::Unknown);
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

/// The rules of the fourth class, on the declarations of the four classes.
#[cfg(test)]
mod tokens {
    use super::*;

    use lus_core::check::CheckInfo;
    use lus_core::ids::TermId;
    use lus_core::testing::Tokens;

    use crate::eval::eval;

    /// The class of `ty` under locals of the types `scope`, as a binder
    /// reads it and as a value held `tracked` does.
    fn classes(t: &Tokens, scope: &[TermId], ty: TermId) -> (Class4, Class4) {
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&t.b.store, &t.b.signature, &info);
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
            Ok((
                class_of(&mut kernel, &cx, &ty)?,
                class_held(&mut kernel, &cx, &ty)?,
            ))
        })();
        match answer {
            Ok(classes) => classes,
            Err::<_, Refusal>(refusal) => panic!("the class refused with {refusal:?}"),
        }
    }

    fn class(t: &Tokens, ty: TermId) -> Class4 {
        classes(t, &[], ty).0
    }

    #[test]
    fn a_declared_type_states_its_class() {
        let t = Tokens::new();
        assert_eq!(class(&t, t.u64_ty), Class4::Many);
        assert_eq!(class(&t, t.thread_ty), Class4::One);
        assert_eq!(class(&t, t.heap_ty), Class4::Tracked);
        assert_eq!(class(&t, t.fact_ty), Class4::Zero);
    }

    #[test]
    fn a_type_is_used_once_when_a_field_is_and_in_the_program_when_a_field_is() {
        let t = Tokens::new();
        // Bytes and a token: in the program, used once.
        assert_eq!(class(&t, t.entry_ty), Class4::One);
        // One constructor over a token and a fact.
        assert_eq!(class(&t, t.holds_ty), Class4::Tracked);
    }

    #[test]
    fn a_type_that_is_used_once_and_needs_a_tag_is_in_the_program() {
        let mut t = Tokens::new();
        // `Option(Heap)`: two constructors that only a tag tells apart.
        let of_heap = t.option_of(t.heap_ty);
        assert_eq!(class(&t, of_heap), Class4::One);
        // `Option(Fact)` is not used once, so it has no tag.
        let of_fact = t.option_of(t.fact_ty);
        assert_eq!(class(&t, of_fact), Class4::Zero);
        let of_word = t.option_of(t.u64_ty);
        assert_eq!(class(&t, of_word), Class4::Many);
        // Through another former: the tag of the inner one is in the program.
        let nested = t.option_of(of_heap);
        assert_eq!(class(&t, nested), Class4::One);
    }

    #[test]
    fn a_type_variable_counts_as_its_sort_says() {
        let mut t = Tokens::new();
        for (sort, of_variable, of_option) in [
            (SortClass::Many, Class4::Many, Class4::Many),
            (SortClass::Zero, Class4::Zero, Class4::Zero),
            (SortClass::One, Class4::Unknown, Class4::Unknown),
            (SortClass::Any, Class4::Unknown, Class4::Unknown),
            // A type that is not in the program may be a token, and a token
            // under a tag is in the program.
            (SortClass::Tracked, Class4::Absent, Class4::Unknown),
        ] {
            let sort = t.b.sort_of(sort);
            let variable = t.b.var(0);
            assert_eq!(classes(&t, &[sort], variable).0, of_variable);
            let option = t.option_of(variable);
            assert_eq!(classes(&t, &[sort], option).0, of_option);
        }
    }

    #[test]
    fn a_zero_type_is_read_by_its_fields_in_a_value_held_tracked() {
        let mut t = Tokens::new();
        let of_heap = t.list_of(t.heap_ty);
        assert_eq!(classes(&t, &[], of_heap), (Class4::Zero, Class4::One));
        let of_word = t.list_of(t.u64_ty);
        assert_eq!(classes(&t, &[], of_word), (Class4::Zero, Class4::Many));
        let of_fact = t.list_of(t.fact_ty);
        assert_eq!(classes(&t, &[], of_fact), (Class4::Zero, Class4::Zero));
        // Inside another type the same reading goes on.
        let nested = t.option_of(of_heap);
        assert_eq!(classes(&t, &[], nested), (Class4::Zero, Class4::One));
    }

    #[test]
    fn a_function_type_is_copied_when_the_function_runs() {
        let mut t = Tokens::new();
        let heap = t.b.written(Written::None, "heap", t.heap_ty);
        // A tracked function is no code.
        let tracked = t.b.tracked_pi(&[heap], t.heap_ty);
        assert_eq!(class(&t, tracked), Class4::Zero);
        // A fact for a result, and a binder declared `tracked`: it runs.
        let takes = t.b.pi(&[heap], t.fact_ty);
        assert_eq!(class(&t, takes), Class4::Many);
        // The same with the token only mentioned is a lemma.
        let mentioned = t.b.written(Written::Ghost, "heap", t.heap_ty);
        let lemma = t.b.pi(&[mentioned], t.fact_ty);
        assert_eq!(class(&t, lemma), Class4::Zero);
        // A binder declared `1` makes it run only once whatever is held
        // once acts as a token does.
        let thread = t.b.written(Written::None, "t", t.thread_ty);
        let waits = t.b.pi(&[thread], t.fact_ty);
        assert_eq!(class(&t, waits), Class4::Zero);
        t.b.signature.set_resources_act(true);
        assert_eq!(class(&t, waits), Class4::Many);
    }

    #[test]
    fn the_kind_of_a_function_is_read_off_its_type() {
        let mut t = Tokens::new();
        let heap = t.b.written(Written::None, "heap", t.heap_ty);
        let word = t.b.written(Written::None, "n", t.u64_ty);
        let sort = t.b.sort();
        let variable = t.b.erased("T", sort);
        let of_variable = t.b.var(0);
        let cases = [
            (t.b.tracked_pi(&[heap], t.heap_ty), Some(Kind::Tracked)),
            (t.b.pi(&[heap], t.heap_ty), Some(Kind::Runs)),
            (t.b.pi(&[heap], t.fact_ty), Some(Kind::Runs)),
            (t.b.pi(&[word], t.fact_ty), Some(Kind::Erased)),
            (
                t.b.pi_of(&[word], t.u64_ty, PiClass::Zero),
                Some(Kind::Erased),
            ),
            // A result of a class not known counts as `1`.
            (t.b.pi(&[variable], of_variable), Some(Kind::Runs)),
            (t.fact_ty, Some(Kind::Erased)),
            (t.u64_ty, Some(Kind::Runs)),
        ];
        // A function that gives a tracked function gives a value of class
        // `0`, so it is erased.
        let inner = t.b.tracked_pi(&[heap], t.heap_ty);
        let gives = t.b.pi(&[word], inner);
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&t.b.store, &t.b.signature, &info);
        let mut kind = |ty: TermId| {
            eval(&mut kernel, &Env::new(), ty)
                .and_then(|ty| kind_by_type(&mut kernel, &ty))
                .ok()
                .flatten()
        };
        for (ty, expected) in cases {
            assert_eq!(kind(ty), expected);
        }
        assert_eq!(kind(gives), Some(Kind::Erased));
    }
}
