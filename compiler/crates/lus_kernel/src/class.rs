//! The class of a type (`lang.md` 1.1, 1.3 rule 2, 1.4, 2.4, 2.5): whether a
//! value of it is in the program, and whether it is used once. Every type has
//! one, read off the type after substitution, and a variable is held at the
//! class of its type. The kernel reads it here on its own values, and counts
//! every use by it.
//!
//! A class is two answers, and each is yes, no, or not known. The four
//! classes of the language are the answers that are all known. `Unknown` and
//! `Absent` are the two the text gives a type whose class it does not fix: a
//! variable of bare `Type` or of `linear Type`, which counts as `linear`, and a variable
//! of `tracked Type`, which counts as `tracked` (`lang.md` 1.3, rule 2).
//! `Once` is a type of a class not known that is known to be used once: it
//! holds a token beside a field that may be in the program or not.
//!
//! The kind of a function is read here too (`lang.md` 1.2, 2.5): erased,
//! tracked, or one that runs, off its function type.

use lus_core::store::Terms;
use std::collections::BTreeMap;

use lus_core::check::Kind;
use lus_core::ids::TypeConId;
use lus_core::ids::{Class, CtorId, FixId, GlobalId, Lvl, MatchId, Origin, TelescopeId, TermId};
use lus_core::library::Known;
use lus_core::term::{Binder, PiClass, SortClass, Term, Written};

use crate::eval::{binder_type, binders, enter, leave, open, whnf};
use crate::formation::{self, Judgment};
use crate::typing::{self, Context, Local};
use crate::value::Few;
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The class of a type: one of the four classes, or one of the two answers of
/// a type whose class the text does not fix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class4 {
    /// `ghost`: a value of it never exists at runtime, and is not counted.
    Zero,
    /// `linear`: a value of it is in the program and used exactly once.
    One,
    /// `free`: a value of it is in the program and used any number of times.
    Many,
    /// `tracked`: a value of it is used exactly once and is not in the
    /// program.
    Tracked,
    /// Not known: a variable of bare `Type` or of `linear Type`, or what is made
    /// of one. It counts as `linear`.
    Unknown,
    /// Not known, and not in the program whatever it is: a variable of
    /// `tracked Type`, or what is made of ones and of facts. It counts as
    /// `tracked`.
    Absent,
    /// Not known, and used once whatever it is: a type with a field known to
    /// be used once and none known to be in the program, beside a field that
    /// may be. `(a: T, access: Access(at, value))` with `T: Type` is `linear`
    /// where `T` is in the program and `tracked` where it is not. It counts
    /// as `linear`.
    Once,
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
    ///
    /// # Cost
    ///
    /// Constant time.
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
            Class4::Once => (Answer::Maybe, Answer::Yes),
        }
    }

    /// The class of two answers. Answers that leave something open and are
    /// not those of `Absent` or of `Once` are `Unknown`: every such class
    /// counts as `linear`.
    fn of_answers(in_program: Answer, used_once: Answer) -> Class4 {
        match (in_program, used_once) {
            (Answer::Yes, Answer::Yes) => Class4::One,
            (Answer::Yes, Answer::No) => Class4::Many,
            (Answer::No, Answer::Yes) => Class4::Tracked,
            (Answer::No, Answer::No) => Class4::Zero,
            (Answer::No, Answer::Maybe) => Class4::Absent,
            (Answer::Maybe, Answer::Yes) => Class4::Once,
            _ => Class4::Unknown,
        }
    }

    /// The class of a whole made of two parts, answer by answer: it is in
    /// the program when a part is, and used once when a part is (`lang.md`
    /// 2.4). So `linear` is above every class, and `free` beside `tracked` gives
    /// `linear`. A part not known leaves its answer open.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// [`lus_core::class::Class4::join`], the class of a whole made of two
    /// parts, `lang.md` 2.4. The kernel keeps two more answers than the core
    /// does, so its table has cases the core's has not.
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

    /// The class a use is counted at: what is not known counts as `linear`, and
    /// as `tracked` when it is not in the program whatever it is (`lang.md`
    /// 1.3, rule 2).
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// [`lus_core::class::Class4::counts_as`], the class a use is counted at
    /// when the class is not known, rule 2 of `lang.md` 1.3.
    pub fn counted(self) -> Class {
        match self {
            Class4::Zero => Class::Zero,
            Class4::One | Class4::Unknown | Class4::Once => Class::One,
            Class4::Many => Class::Many,
            Class4::Tracked | Class4::Absent => Class::Tracked,
        }
    }

    /// The class when it is known: the rules give it whatever the type
    /// variables stand for (`lang.md` 1.3, rule 2).
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn known(self) -> Option<Class> {
        match self {
            Class4::Zero => Some(Class::Zero),
            Class4::One => Some(Class::One),
            Class4::Many => Some(Class::Many),
            Class4::Tracked => Some(Class::Tracked),
            Class4::Unknown | Class4::Absent | Class4::Once => None,
        }
    }

    /// True when the type is known to be used once (`lang.md` 1.3, rule 2):
    /// the rules give that it is used once whatever its type variables stand
    /// for. Its class is known to be `linear` or `tracked`, or a field of it is
    /// of such a type and its own class is not known.
    ///
    /// # Mirrors
    ///
    /// [`lus_core::class::known_class_of`], the class a type has with no
    /// variable deciding it, which is what "known to be used once" reads,
    /// `lang.md` 1.2 and rule 2 of 1.3.
    pub fn known_once(self) -> bool {
        self.answers().1 == Answer::Yes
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
/// program: a `free` field is only mentioned, and a `linear` field is held `tracked`
/// in its turn. Every field of an erased value is erased.
///
/// # Cost
///
/// Constant time: one case of a table.
///
/// # Mirrors
///
/// [`lus_core::check::count::held_in`], the table of `lang.md` 2.4.
///
/// # Called by
///
/// `crate::atomic::Walk::call`, `crate::marks::Walk::holds`,
/// `crate::marks::Walk::count_term`, `crate::marks::Walk::held_by`,
/// [`crate::typing::binding_scale_in`].
pub fn held(whole: Class, field: Class) -> Class {
    match (whole, field) {
        (Class::Zero, _) | (_, Class::Zero) => Class::Zero,
        (Class::One | Class::Many, field) => field,
        (Class::Tracked, Class::Many) => Class::Zero,
        (Class::Tracked, Class::One | Class::Tracked) => Class::Tracked,
    }
}

/// True when a type of class `class` is a member of `c Type` (`lang.md`
/// 1.3, rule 2): `free Type` holds the types of class `free`, `linear Type` those of
/// class `linear` or `free`, `tracked Type` those of class `tracked` or `ghost`, `ghost Type`
/// those of class `ghost`, and `Type` every type. A class not known is a member
/// by the class it counts as, and the type that stands for it is checked
/// where that type is given.
///
/// # Cost
///
/// Constant time: one case of a table.
///
/// # Mirrors
///
/// [`lus_core::class::fits`], membership of a type in a sort of a class, rule 2
/// of `lang.md` 1.3. The kernel has two more answers than the core, and places
/// them in the sorts of the classes they count as; the core has neither.
///
/// # Called by
///
/// `crate::typing::class_fits_step`.
pub fn fits(class: Class4, sort: SortClass) -> bool {
    match sort {
        SortClass::Any => true,
        SortClass::Tracked => matches!(class, Class4::Tracked | Class4::Zero | Class4::Absent),
        // A claim is of class `0`; which types of that class are claims is
        // asked of the type itself, where its class is (`lang.md` 1.4).
        SortClass::Zero | SortClass::Prop => class == Class4::Zero,
        SortClass::One => matches!(
            class,
            Class4::One | Class4::Many | Class4::Unknown | Class4::Once
        ),
        SortClass::Many => class == Class4::Many,
    }
}

/// The class of a variable whose type ends in the sort `sort` (`lang.md`
/// 1.3, rule 2): `free Type` and `ghost Type` say it, and the others leave it not
/// known, with what it counts as.
fn of_sort(sort: SortClass) -> Class4 {
    match sort {
        SortClass::Any | SortClass::One => Class4::Unknown,
        SortClass::Tracked => Class4::Absent,
        SortClass::Zero | SortClass::Prop => Class4::Zero,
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
        SortClass::Zero | SortClass::Prop => Class4::Zero,
        SortClass::One => Class4::One,
        SortClass::Many => Class4::Many,
    }
}

/// The class of the sort that `ty`, a closed type, ends in once it is given
/// the calls of `spine`, when it is written so: a function type for each
/// call, and a sort after them. A function type is one whatever its
/// binders are given, and a sort is one under any variables. `None` for any
/// other type or spine, which is read by evaluating it.
fn written_sort<S: Terms>(kernel: &Kernel<'_, S>, ty: TermId, spine: &[Elim]) -> Option<SortClass> {
    let mut ty = ty;
    for elim in spine {
        let (Elim::App(_), Some(Term::Pi(_, result, _))) = (elim, kernel.store.term(ty)) else {
            return None;
        };
        ty = result;
    }
    match kernel.store.term(ty) {
        Some(Term::Sort(_, sort)) => Some(sort),
        _ => None,
    }
}

/// The class `tracked T` declares a binder of, where `T` is of class `class`
/// and is of class `held` as a value held `tracked` reads it (`lang.md`
/// 1.2, 2.4). The mark is read at the instance: on a type used once the
/// binder owns the value out of the program; on a type of class `free` it only
/// mentions it; on a type of class `ghost` it holds a fact and nothing is
/// counted, unless the type is a `ghost type` whose fields may be used once,
/// which the binder then owns. On a type whose class is not known the
/// binder is held as the mark says.
fn read_tracked(class: Class4, held: Class4) -> Class4 {
    match class {
        Class4::Many => Class4::Zero,
        Class4::Zero if held.never_once() => Class4::Zero,
        Class4::Zero
        | Class4::One
        | Class4::Tracked
        | Class4::Unknown
        | Class4::Absent
        | Class4::Once => Class4::Tracked,
    }
}

/// The class a binder whose type is `ty` is declared of under the mark
/// `written` at the head of its type, or `None` with nothing written
/// (`lang.md` 1.2): `ghost T` only mentions the value, `linear T` uses it once, and
/// `tracked T` is read at the class of `T` ([`read_tracked`]).
fn of_mark<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Option<Class4>, Refusal> {
    Ok(match written {
        Written::None => None,
        Written::Ghost => Some(Class4::Zero),
        Written::Once => Some(Class4::One),
        Written::Tracked => {
            let class = class_of(kernel, cx, ty)?;
            let held = match class {
                Class4::Zero => class_held(kernel, cx, ty)?,
                other => other,
            };
            Some(read_tracked(class, held))
        }
    })
}

/// The class a binder whose type is `ty` is declared of, by its type and
/// what is written at the head of it (`lang.md` 1.2): `ghost T` only mentions the
/// value, `tracked T` owns it out of the program where `T` is used once,
/// `linear T` uses it once, and with nothing written the binder has the class of
/// its type.
///
/// # Cost
///
/// Reads the mark first. A mark of `ghost` or `linear` is constant. A mark of `tracked`
/// is one [`class_of`] of `ty`, and a second one, [`class_held`], when the type
/// is of class `ghost`. With no mark it is one [`class_of`]. Its cost is that of
/// the walk of `ty` there.
///
/// # Mirrors
///
/// [`lus_core::check::typing::class_at`], the class a binder is declared of
/// from its mark and its type, `lang.md` 1.2.
///
/// # Called by
///
/// [`counting`].
pub fn declared<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Class4, Refusal> {
    match of_mark(kernel, cx, written, ty)? {
        Some(class) => Ok(class),
        None => class_of(kernel, cx, ty),
    }
}

/// The class a binder whose type is `ty` counts at, under what is written at
/// the head of its type (`lang.md` 1.2): the class it is declared of, where
/// a class not known counts as rule 2 of 1.3 says.
///
/// # Cost
///
/// One [`declared`], so one or two reads of the type by [`class_of`].
///
/// # Mirrors
///
/// [`lus_core::check::typing::class_at`], the class a binder counts at,
/// `lang.md` 1.2; a class not known counts as rule 2 of 1.3 says.
///
/// # Called by
///
/// [`crate::action::is_term`], `crate::atomic::Walk::passes_opened`,
/// `crate::atomic::Walk::gives_cells`, `crate::atomic::Walk::gives_in`,
/// `crate::atomic::Walk::open_state`, `crate::atomic::Walk::looped`.
pub fn counting<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<Class, Refusal> {
    Ok(declared(kernel, cx, written, ty)?.counted())
}

/// The class a field of type `ty` is held at inside a value held at `whole`
/// (`lang.md` 2.4). Inside a value held `tracked` a field of a `ghost type` has
/// the class its own fields give: the mark before `type` only sets the class
/// of a binder that writes nothing.
///
/// # Cost
///
/// One read of the class of `ty`: [`class_held`] when `whole` is `tracked` and
/// nothing is written, else the cost of [`declared`]. Then a table lookup in
/// [`held`].
///
/// # Mirrors
///
/// [`lus_core::check::typing::held_at`], the class a field is held at inside a
/// value held at the class of its holder, `lang.md` 2.4.
///
/// # Called by
///
/// `crate::atomic::Walk::walk_term`, `crate::atomic::Walk::built`,
/// `crate::forms::record_of`, `crate::marks::Walk::held_by`,
/// `crate::marks::Walk::open_branch`, `crate::marks::Walk::open_fields`.
pub fn field_held<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    whole: Class,
    written: Written,
    ty: &Value,
) -> Result<Class, Refusal> {
    let class = match of_mark(kernel, cx, written, ty)? {
        Some(class) => class,
        None if whole == Class::Tracked => class_held(kernel, cx, ty)?,
        None => class_of(kernel, cx, ty)?,
    };
    Ok(held(whole, class.counted()))
}

/// True when a binder or a result declared of class `class` makes what takes
/// or gives it act as a token does (`lang.md` 1.2, rule 6 of 1.3): its type
/// is known to be used once, whether its class is known or not, or it counts
/// as `tracked`, as `P` with `P: tracked Type` does: what it holds is counted
/// as a token at every instance.
pub fn acts(class: Class4) -> bool {
    class.known_once() || class == Class4::Absent
}

/// Checks what is written at the head of a binder's type against the type
/// (`lang.md` 1.2). A mark on a type of a class not known is read at each
/// instance, and the type an instance gives is a type no source wrote: `y:
/// tracked T` at `T = Token` is `y: tracked Token`. So a mark that says what
/// the type says already is no error of the core, and the only mark a type
/// cannot have is `linear T` on a type that is not in the program: `T` has to be
/// of class `free` or `linear` there. `tracked T` and `ghost T` fit every type.
///
/// # Cost
///
/// Constant, but for the mark `linear`, which reads the class of `ty` with one
/// [`class_of`].
///
/// # Mirrors
///
/// `lus_elab::function::mark_on`, the mark in front of a binder's type against
/// the class of the type, `lang.md` 1.2. The elaborator reads the type before
/// substitution and refuses the once mark on a type known to be used once; the
/// kernel reads instances too, so it has to accept that mark on a type whose
/// class is once at an instance.
///
/// # Called by
///
/// `crate::typing::open_binder`, `crate::typing::app_type`,
/// `crate::typing::let_body`.
pub fn check_written<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    written: Written,
    ty: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let fits = match written {
        Written::None | Written::Ghost | Written::Tracked => true,
        Written::Once => matches!(
            class_of(kernel, cx, ty)?,
            Class4::Many | Class4::One | Class4::Unknown | Class4::Once
        ),
    };
    if fits {
        Ok(())
    } else {
        Err(kernel.refuse(at, Why::Class))
    }
}

/// How many answers [`class_of`] keeps. On `std/`, a type and its context
/// asked within the last sixteen answers are a fifth of the calls; the
/// last answer alone is a twentieth.
const CLASSES_KEPT: usize = 16;

/// The class of the type `ty`, whose variables are the locals of `cx`
/// (`lang.md` 1.3, rule 2). The class of a type reads the types of the
/// locals and nothing else of `cx`, so the last answers are kept with the
/// type and the context each was found for: a call asks it of the type of
/// an argument to count the argument, and again to read the value given,
/// with other types asked in between.
///
/// # Cost
///
/// Reads the type by its head: one `whnf` per node it reaches, going down tuple
/// fields, the binders and the result of a function type, the element of an
/// array and the arguments of a type former. The class formula of a former is
/// computed once and kept in `kernel.formulas`; each use of it reads the class
/// of the arguments the formula names. A `match` that does not reduce is read
/// branch by branch, and a branch that holds the same `match` again is read a
/// second time. A call of a definition declared to give a `ghost Type` or a `*
/// Type` is not unfolded. The last [`CLASSES_KEPT`] answers are kept by the
/// identity of the type and of the list of locals, so asking again for a
/// type asked lately in the same locals is a scan of those that compares
/// addresses. A type known to mention no variable is kept for the whole run
/// by its address, so asking for it again is one lookup in any context.
///
/// # Invariants
///
/// Reads the types of the locals of `cx` and nothing else of it. Keeps its
/// answers in `kernel.last_classes`, the latest used first, and those of a
/// type known to mention no variable in `kernel.closed_classes`.
///
/// # Mirrors
///
/// [`lus_core::class::class_of`], the class of a type, rule 2 of `lang.md` 1.3
/// and 2.4. The core gives five answers where the kernel gives seven.
///
/// # Called by
///
/// `crate::action::holds_action`, [`crate::cells::array_type`],
/// `crate::cells::named_at`, `crate::cells::held_by_name_at`,
/// `crate::cells::given_values`, [`crate::formation::Walk::read_type`].
pub fn class_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Class4, Refusal> {
    if let Some((_, class, reads)) = kernel.closed_classes.get(&ty.address())
        && lus_core::read_set::replay(reads)
    {
        return Ok(*class);
    }
    let kept = &mut kernel.last_classes;
    if let Some(at) = kept.iter().position(|(was, under, _, reads)| {
        was.same(ty) && under.same_locals(cx) && lus_core::read_set::replay(reads)
    }) {
        let found = kept.remove(at);
        let class = found.2;
        kept.insert(0, found);
        return Ok(class);
    }
    let (class, reads) = lus_core::read_set::capture(|| Walk::new(kernel, false).class_of(cx, ty));
    let class = class?;
    // A type that mentions no variable reads no local, so its class holds
    // in every context.
    if ty.known_reach().is_some_and(|reach| reach.within(Lvl(0))) {
        kernel
            .closed_classes
            .insert(ty.address(), (ty.clone(), class, reads));
        return Ok(class);
    }
    let kept = &mut kernel.last_classes;
    kept.truncate(CLASSES_KEPT - 1);
    kept.insert(0, (ty.clone(), cx.clone(), class, reads));
    Ok(class)
}

/// The class of the type `ty` as a value held `tracked` reads it (`lang.md`
/// 2.4): a `ghost type` in it has the class its fields give.
///
/// # Cost
///
/// As [`class_of`], with every `ghost type` read by its fields, so it walks the
/// fields of such a type that [`class_of`] takes as `ghost` at once. It keeps no
/// answer: each call walks. The formulas it uses are kept apart from those of
/// [`class_of`], by former and by this reading.
///
/// # Mirrors
///
/// [`lus_core::class::class_held_tracked`], the class of a type as a value held
/// without a position in the program reads it, `lang.md` 2.4.
///
/// # Called by
///
/// [`of_mark`], [`field_held`].
pub fn class_held<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Class4, Refusal> {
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

/// Reads the kind off a definition's type (`lang.md` 1.2, 2.5). `ghost function`
/// is erased and `tracked function` is tracked. A function type with a
/// result is a type is erased whatever its binders are. Any other with a
/// binder declared of a type known to be used once runs. The rest is read
/// down its chain of results: it is erased when what it finally gives is of
/// class `ghost` or is a type.
fn by_type<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<ByType, Refusal> {
    let mut walk = Walk::new(kernel, false);
    let mut cx = Context::new();
    let mut ty = ty.clone();
    let mut function = false;
    loop {
        let normal = whnf(walk.kernel, &ty)?;
        let ValueKind::Pi(telescope, closure, class) = normal.kind() else {
            return Ok(match walk.class_of(&cx, &normal)? {
                Class4::Zero => ByType::Known(Kind::Erased),
                // What is used once whatever it is is never of class `ghost`.
                Class4::One | Class4::Many | Class4::Tracked | Class4::Once => {
                    ByType::Known(Kind::Runs)
                }
                Class4::Unknown | Class4::Absent => ByType::Open { function },
            });
        };
        match class {
            PiClass::Zero => return Ok(ByType::Known(Kind::Erased)),
            // A function that gives a tracked function gives a value of
            // class `ghost`.
            PiClass::Tracked if function => return Ok(ByType::Known(Kind::Erased)),
            PiClass::Tracked => return Ok(ByType::Known(Kind::Tracked)),
            PiClass::Computed => {}
        }
        let once = walk.takes_once(&cx, telescope)?;
        let (inner, vars) = open_binders(walk.kernel, &cx, telescope)?;
        let result = open(walk.kernel, closure, &vars, Origin::CHECKER)?;
        // A function whose result is a type is erased whatever its binders
        // are (`lang.md` 1.2).
        if is_sort(walk.kernel, &result)? {
            return Ok(ByType::Known(Kind::Erased));
        }
        if once {
            return Ok(ByType::Known(Kind::Runs));
        }
        function = true;
        ty = result;
        cx = inner;
    }
}

/// True when `ty` is a sort: what is of it is a type.
fn is_sort<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    Ok(matches!(whnf(kernel, ty)?.kind(), ValueKind::Sort(..)))
}

/// The kind a definition's type states (`lang.md` 1.2, 2.5): erased, tracked,
/// or one that runs. A function whose result is of a class not known runs:
/// such a result counts as `linear`, and `ghost function` is how that function is
/// erased. `None` for a type that is no function type and whose class is not
/// known.
///
/// # Cost
///
/// Walks the chain of curried function types once. For each one it takes the
/// `whnf`, reads the class of every binder (one [`class_of`] each, until one is
/// known to be used once), opens the binders again, which evaluates each binder
/// type a second time, and takes the `whnf` of the result to see whether it is
/// a sort. At the end it reads the class of the last result. So it is linear in
/// the number of curried binders, each with the cost of a [`class_of`] on its
/// type. Nothing is kept.
///
/// # Mirrors
///
/// `lus_core::check::erased::by_type`, the kind of a definition by its type,
/// `lang.md` 1.2 and 2.5.
///
/// # Called by
///
/// [`crate::action::kind_of`], `crate::marks::Walk::global`.
pub fn kind_by_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Kind>, Refusal> {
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
///
/// # Cost
///
/// As [`kind_by_type`]: it is the same walk, read as a yes or a no.
///
/// # Mirrors
///
/// `lus_core::check::erased::erased_by_type`, whether the type of a
/// definition makes it erased, `lang.md` 1.2 and 2.5.
///
/// # Called by
///
/// `crate::marks::Walk::mention`.
pub fn erased_by_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<bool>, Refusal> {
    Ok(match by_type(kernel, ty)? {
        ByType::Known(kind) => Some(kind == Kind::Erased),
        ByType::Open { .. } => None,
    })
}

/// The kind of the function type `ty`, whose variables are the locals of
/// `cx` (`lang.md` 1.2, 2.5); `None` when `ty` is no function type.
///
/// # Cost
///
/// One `whnf` of `ty`, then the kind of the one function type: it opens the
/// binders and the result (evaluating each binder type), takes the `whnf` of
/// the result, and then reads the class of each binder with [`class_of`], which
/// evaluates each binder type a second time, and of the result once. Linear in
/// the binders of the one function type, and the cost of the class reads on
/// them. Nothing is kept.
///
/// # Mirrors
///
/// `lus_core::check::erased::by_type`, the kind of a function type, `lang.md`
/// 1.2 and 2.5.
///
/// # Called by
///
/// [`crate::action::loop_acts_by_type`], `crate::action::held_at_zero`,
/// [`crate::action::is_term`], `crate::atomic::Walk::head`,
/// [`kind_of_global`], [`crate::formation::Walk::function`],
/// [`crate::ending::check_code_only`].
pub fn kind_of_function<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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

/// The kind of the function type `ty`, whose variables are the locals of
/// `cx`, as [`kind_of_function`] finds it; `None` where the class of what it
/// gives is not known yet, so an instance of the variables may change the
/// kind, and where `ty` is no function type.
///
/// # Cost
///
/// As [`kind_of_function`], down the chain of function types the result
/// gives while their classes are computed.
///
/// # Called by
///
/// [`crate::conv::kinds_apart`].
pub(crate) fn known_kind_of_function<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Option<Kind>, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, class) = normal.kind() else {
        return Ok(None);
    };
    Walk::new(kernel, false).pi_kind_known(cx, telescope, closure, *class)
}

/// The kind of the type of the global `id`, as [`kind_of_function`] finds
/// it. The type is closed, so the kind is found once, in the empty context.
///
/// # Cost
///
/// Constant after the first call for a global: the answer is kept in
/// `kernel.function_kinds` by global. The first call evaluates the declared
/// type and runs [`kind_of_function`] on it once.
///
/// # Invariants
///
/// The type of a global is closed, so the kind is the same in every context and
/// the table is never cleared by a check.
///
/// # Mirrors
///
/// `lus_core::check::erased::by_type`, the kind of a declared function,
/// `lang.md` 1.2 and 2.5.
///
/// # Called by
///
/// [`crate::action::is_term`], `crate::cells::given_values`,
/// `crate::typing::app_type`.
pub fn kind_of_global<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    at: Origin,
) -> Result<Option<Kind>, Refusal> {
    if let Some((known, reads)) = kernel.function_kinds.get(&id)
        && lus_core::read_set::replay(reads)
    {
        return Ok(*known);
    }
    let (kind, reads) = lus_core::read_set::capture(|| {
        let Some(decl) = kernel.signature.global(id).copied() else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        let ty = crate::eval::eval(kernel, &Env::new(), decl.ty)?;
        kind_of_function(kernel, &Context::new(), &ty)
    });
    let kind = kind?;
    kernel.function_kinds.insert(id, (kind, reads));
    Ok(kind)
}

/// True when the function type `ty`, written `ghost function`, would be erased
/// with nothing written: the mark says what the result says already
/// (`lang.md` 1.2).
///
/// # Cost
///
/// One `whnf` of `ty`, and for a `ghost function` one [`kind_of_function`]-like
/// read of the function type: it opens the binders and the result, reads the
/// class of each binder and of the result, with the same cost.
///
/// # Mirrors
///
/// `lus_core::check::erased::says_nothing`, where a function marked erased
/// that its result already erases is refused, `lang.md` 1.2.
///
/// # Called by
///
/// `crate::typing::zero_function`.
pub fn erased_unwritten<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, PiClass::Zero) = normal.kind() else {
        return Ok(false);
    };
    let kind = Walk::new(kernel, false).pi_kind(cx, telescope, closure, PiClass::Computed)?;
    Ok(kind == Kind::Erased)
}

/// True when a binder of the function type `ty`, or its result, is declared
/// of a type known to be used once (rule 6 of `lang.md` 1.3): a
/// function of that type takes or gives a value used once. False for a type
/// that is no function type.
///
/// # Cost
///
/// One [`takes_or_gives_once_in`] in the empty context.
///
/// # Mirrors
///
/// [`lus_core::check::action::acts_by_type`], whether a function of the type
/// takes or gives a value used once, rule 6 of `lang.md` 1.3.
///
/// # Called by
///
/// `crate::action::acts_by_type`, [`crate::action::loop_acts_by_type`].
pub fn takes_or_gives_once<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<bool, Refusal> {
    takes_or_gives_once_in(kernel, &Context::new(), ty)
}

/// [`takes_or_gives_once`] for a function type whose variables are the
/// locals of `cx`.
///
/// # Cost
///
/// One `whnf` of `ty`. Then it reads the class of each binder, stopping at the
/// first that is known to be used once, and, when none is, opens the binders
/// again (evaluating each binder type a second time) and reads the class of the
/// result. Linear in the binders of that one function type; the curried
/// function types after the first are not walked.
///
/// # Mirrors
///
/// [`lus_core::check::action::acts_by_type`], the same question for a type
/// under variables, rule 6 of `lang.md` 1.3. The core walks every curried
/// function type; this reads the first one only.
///
/// # Called by
///
/// [`crate::action::acts_through`], [`crate::action::is_term`],
/// [`takes_or_gives_once`], [`crate::formation::Walk::function`],
/// [`crate::ending::check_code_only`].
pub fn takes_or_gives_once_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
        return Ok(false);
    };
    let mut walk = Walk::new(kernel, false);
    if walk.takes_once(cx, telescope)? {
        return Ok(true);
    }
    let (inner, vars) = open_binders(walk.kernel, cx, telescope)?;
    let result = open(walk.kernel, closure, &vars, Origin::CHECKER)?;
    let class = walk.class_of(&inner, &result)?;
    Ok(acts(class))
}

/// True when a value of the type `ty` holds a code address: `ty` is a
/// function type that runs, or a tuple type, a `type` or an array with a
/// field in the program whose type holds one (`lang.md` 2.5, rule 6 of 1.3).
/// A type variable holds none.
///
/// # Cost
///
/// One [`crate::formation::Walk::read`] of the type under the judgment that no
/// code is held. It walks the type and stops at the first part that holds some;
/// the number of types it reads is bounded by a fixed limit, after which it
/// refuses.
///
/// # Mirrors
///
/// [`lus_core::class::holds_code_address`], whether a value of the type may
/// hold a code address, `lang.md` 2.5 and rule 6 of 1.3.
///
/// # Called by
///
/// [`crate::action::is_term`].
pub fn holds_code<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(!formation::Walk::new(Judgment::NoCode).read(kernel, cx, ty)?)
}

/// True when a value of the type `ty` may hold an action by its type: `ty`
/// is a function type that runs or is tracked and takes or gives a value
/// used once, or has such a field in the program (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// One [`crate::formation::Walk::read`] of the type under the judgment that no
/// action is held. It walks the type and stops at the first part that holds
/// one; the number of types it reads is bounded by a fixed limit, after which
/// it refuses.
///
/// # Called by
///
/// `crate::action::holds_action`.
pub fn may_hold_action<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(!formation::Walk::new(Judgment::NoAction).read(kernel, cx, ty)?)
}

/// Goes under the binders of a telescope: each is a local of its type, a
/// variable of the next level. It gives the context with them in scope and
/// their variables.
///
/// # Cost
///
/// Linear in the binders of the telescope: one evaluation of each binder type
/// and one more local pushed on the context. The context shares its list of
/// locals with the one it came from, so a push does not copy it.
///
/// # Called by
///
/// `crate::atomic::Walk::passes_opened`,
/// `crate::atomic::Walk::gives_cells`, `crate::atomic::Walk::gives_in`,
/// [`by_type`], [`takes_or_gives_once_in`], [`check_declared`].
pub fn open_binders<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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

/// A `match` that does not reduce, with the body of each of its branches
/// and the context the body stands in.
pub(crate) type Waiting = (MatchId, Vec<(Context, Value)>);

/// The branches of a `match` that does not reduce, when the type `normal`,
/// in weak head normal form, is one: the `match`, and the body of each
/// branch, the catch-all last, with the context it stands in, `cx` with the
/// fields of its constructor and its hypotheses as variables. A judgment
/// that looks at a type reads such a `match` branch by branch (`lang.md`
/// 3.6, 3.8). `None` for any other type, and where the type of what the
/// `match` takes apart is not read.
///
/// # Cost
///
/// Reads the type of what the `match` takes apart by walking its spine: one
/// `whnf` per elimination, and an application or a projection of the value for
/// each. Then it opens each branch, its fields and its hypotheses, and
/// evaluates the body of every branch and of the catch-all. So it is linear in
/// the spine plus, over the branches, the fields and the size of what the body
/// evaluates to. Nothing is kept: the next call for the same type does it
/// again.
///
/// # Called by
///
/// [`crate::formation::Walk::read_type`].
pub(crate) fn waiting_match<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    normal: &Value,
) -> Result<Option<Waiting>, Refusal> {
    let (head, ty, spine) = match normal.kind() {
        ValueKind::Var(lvl, spine) => {
            let Some(local) = cx.at_level(*lvl) else {
                return Ok(None);
            };
            (Value::var(*lvl), local.ty.clone(), spine)
        }
        ValueKind::Global(id, spine, instance) => {
            let ty = crate::eval::type_at(kernel, *id, instance, Origin::CHECKER)?;
            let head = Value::new(ValueKind::Global(*id, Few::new(), instance.clone()));
            (head, ty, spine)
        }
        _ => return Ok(None),
    };
    let Some((Elim::Match(id, env), before)) = spine.split_last() else {
        return Ok(None);
    };
    let mut walk = Walk::new(kernel, false);
    let scrutinee = walk.spine_type(&head, &ty, before)?;
    let bodies = walk.branch_bodies(cx, scrutinee, *id, env)?;
    Ok(bodies.map(|bodies| (*id, bodies)))
}

/// The type of the head `head`, of type `ty`, once it is given the
/// eliminations of `spine`: a call gives the result of the function type at
/// its arguments, a projection the type of that field of a tuple or a
/// record, and a `match` its motive. `None` where the type is not one an
/// elimination reads.
///
/// # Cost
///
/// One `whnf` per elimination, and an application, a projection or a
/// `match` of the head for each. Nothing is kept.
///
/// # Called by
///
/// `crate::claims::ends_in_claims`, `crate::conv::declared_after`.
pub(crate) fn type_after<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    head: &Value,
    ty: &Value,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    Walk::new(kernel, false).spine_type(head, ty, spine)
}

/// Checks the class written in front of a `type` against its fields
/// (`lang.md` 2.4): `ghost type`, `linear type` and `tracked type` are always
/// accepted, and `free type` is refused when a field is used once, or is of a
/// class not known, which counts as used once. A field of class `ghost` is no
/// field in the program, so a `free type` whose fields give the class `ghost` is
/// accepted.
///
/// # Cost
///
/// Constant for a type former that does not declare class `free`. For one that
/// does, it opens the parameters and then, for each field of each constructor,
/// evaluates the type of the field and builds its class formula (a walk of the
/// field type, like [`class_of`]) and evaluates it with the parameters as
/// variables. So it is one walk of every field type of the former, once per
/// check of the former.
///
/// # Mirrors
///
/// `lus_elab::inductive::declared_class`, the class written before the keyword
/// of a type former against the structural one, `lang.md` 2.4.
///
/// # Called by
///
/// `crate::typing::check_type_con_parts`.
pub fn check_declared<S: Terms>(kernel: &mut Kernel<'_, S>, id: TypeConId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if decl.class != Some(Class::Many) {
        return Ok(());
    }
    let (params, ctors) = (decl.own_params, decl.ctors.clone());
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
            .and_then(|decl| store.telescope(decl.own_fields))
            .map(<[Binder]>::to_vec)
        else {
            return Err(walk.refuse(Why::Malformed));
        };
        let mut inner = cx.clone();
        let mut values = vars.clone();
        for binder in &fields {
            let env = Env::new().extend(&values);
            let ty = crate::eval::eval(walk.kernel, &env, binder.ty)?;
            let formula = walk.field_formula(&inner, binder.written, &ty, count)?;
            let class = walk.evaluate(&inner, &formula, &vars)?;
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
    /// A function type whose result has that class: `ghost` when the result is
    /// `ghost`, `free` otherwise (`lang.md` 2.5).
    Runs(Box<Formula>),
    /// A function type that runs when one of these binders is declared of a
    /// type known to be used once, and has the class the last formula gives
    /// otherwise (`lang.md` 1.2).
    Takes(Vec<Formula>, Box<Formula>),
    /// The fields of that former, which has several constructors: the class
    /// they give, in the program when it is used once and the constructors
    /// need a tag at the instance (`lang.md` 2.4, 3.3).
    Former(TypeConId, Box<Formula>),
    /// The fields of a former whose constructors need a tag.
    Tagged(Box<Formula>),
    /// A field written `tracked T`, read at the instance (`lang.md` 1.2).
    Marked {
        /// The class of `T`.
        class: Box<Formula>,
        /// The class of `T` as a value held `tracked` reads it.
        held: Box<Formula>,
    },
    /// The field at that place of that constructor, read at the instance:
    /// its type waits on a parameter in a way no part of a formula names, as
    /// `gate: K.Gate` does, where `K.Gate` is a type only once `K` is given.
    /// The class of an applied type is computed after substitution (`lang.md`
    /// 1.3, rule 2).
    Field {
        /// The constructor.
        ctor: CtorId,
        /// The place of the field among its fields, from zero.
        place: usize,
        /// How many of the arguments are the parameters.
        params: usize,
    },
    /// A part that is read only at the instance, as [`Formula::Field`]
    /// says, before the field it stands in is known.
    Instance,
}

/// The walk of one question: the formers whose formula is being computed, the
/// outermost first, and the first of them a recursive occurrence reached.
struct Walk<'k, 'a, S: Terms> {
    kernel: &'k mut Kernel<'a, S>,
    /// True when the question is asked of a field of a value held
    /// `tracked`: a `ghost type` is then read by its fields (`lang.md` 2.4).
    through: bool,
    in_progress: Vec<TypeConId>,
    touched: Option<usize>,
    /// The `match`es that do not reduce whose branches are being read, the
    /// outermost first, each with the class its branches share once they
    /// are known to share one.
    matches: Vec<(MatchId, Option<Class4>)>,
    /// True when the type just read holds a `match` being read whose class
    /// was not known yet.
    again: bool,
}

impl<'k, 'a, S: Terms> Walk<'k, 'a, S> {
    fn new(kernel: &'k mut Kernel<'a, S>, through: bool) -> Self {
        Walk {
            kernel,
            through,
            in_progress: Vec::new(),
            touched: None,
            matches: Vec::new(),
            again: false,
        }
    }
}

impl<S: Terms> Walk<'_, '_, S> {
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
        if let Some(class) = self.call_of_a_stated_sort(cx, ty)? {
            return Ok(class);
        }
        if let Some(class) = self.call_that_waits(cx, ty)? {
            return Ok(class);
        }
        let ty = whnf(self.kernel, ty)?;
        let builtins = lus_core::signature::Signature::builtins(self.kernel.signature);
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
            // only one it may state is `ghost` (`lang.md` 2.13): a tuple type
            // written `linear` or `free` would count its fields at a class they do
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
            ValueKind::TypeCon(id, args, ..) => {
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
            ValueKind::Global(id, spine, ..) => {
                if Some(*id) == builtins.global(Known::EffectsText) && spine.is_empty() {
                    return Ok(Class4::Many);
                }
                self.global(cx, *id, spine)
            }
            ValueKind::Var(lvl, spine) => self.variable(cx, *lvl, spine),
            ValueKind::Fix(id, env, spine) => self.local_function(cx, &ty, *id, env, spine),
            // A hole standing as a type: stuck, and what is not known counts
            // as `linear` (`lang.md` 1.3, rule 2). A `match` that waits on it has
            // the class its branches share.
            ValueKind::Decided(_, spine) => match spine.split_last() {
                Some((Elim::Match(id, env), _)) => self.stuck_match(cx, None, *id, env),
                _ => Ok(Class4::Unknown),
            },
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
            // A frame mark is a token: counted, and not in the program
            // (`lang.md` 2.10).
            ValueKind::Frame(_) => Ok(Class4::Tracked),
            // A `cast` standing as a type is one between two sorts that do
            // not convert: what it is is not known, and counts as `1`.
            ValueKind::Cast(..) => Ok(Class4::Unknown),
            ValueKind::Proof(..) => Err(self.refuse(Why::Malformed)),
            ValueKind::Lam(..)
            | ValueKind::Tuple(_)
            | ValueKind::Ctor(..)
            | ValueKind::Nat(_)
            | ValueKind::Integer(..)
            | ValueKind::Str(_)
            | ValueKind::FieldAt(..)
            | ValueKind::ArmAt(..)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_)
            | ValueKind::ConstantAt(_)
            | ValueKind::FrozenConstant(_)
            | ValueKind::ValueAt(..)
            | ValueKind::FrozenValue(..) => Err(self.refuse(Why::Malformed)),
        }
    }

    /// True when a `type` written with the class `class` is read by its
    /// fields all the same: a `ghost type` inside a value held `tracked`
    /// (`lang.md` 2.4).
    fn reads_fields(&self, class: Class) -> bool {
        self.through && class == Class::Zero
    }

    /// The class a field or a binder is declared of in a whole, under what
    /// is written at the head of its type: a field written `ghost` adds nothing,
    /// and a copyable value used once is used once.
    fn field(&mut self, cx: &Context, binder: &Binder, ty: &Value) -> Result<Class4, Refusal> {
        match binder.written {
            Written::None => self.class_of(cx, ty),
            Written::Ghost => Ok(Class4::Zero),
            Written::Once => Ok(Class4::One),
            Written::Tracked => {
                let class = self.class_of(cx, ty)?;
                let held = match class {
                    Class4::Zero => self.held(|walk| walk.class_of(cx, ty))?,
                    other => other,
                };
                Ok(read_tracked(class, held))
            }
        }
    }

    /// What `read` gives when a `ghost type` is read by its fields, as inside a
    /// value held `tracked` (`lang.md` 2.4).
    fn held<T>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<T, Refusal>,
    ) -> Result<T, Refusal> {
        let through = std::mem::replace(&mut self.through, true);
        let found = read(self);
        self.through = through;
        found
    }

    /// The class a field of type `ty` is declared of under the mark
    /// `written`, as a formula over the `params` parameters: what a mark
    /// states is a constant, and `tracked T` is read at the instance.
    fn field_formula(
        &mut self,
        cx: &Context,
        written: Written,
        ty: &Value,
        params: usize,
    ) -> Result<Formula, Refusal> {
        Ok(match written {
            Written::None => self.formula_of(cx, ty, params)?,
            Written::Ghost => Formula::Constant(Class4::Zero),
            Written::Once => Formula::Constant(Class4::One),
            Written::Tracked => {
                let class = self.formula_of(cx, ty, params)?;
                let held = self.held(|walk| walk.formula_of(cx, ty, params))?;
                simplify(Formula::Marked {
                    class: Box::new(class),
                    held: Box::new(held),
                })
            }
        })
    }

    /// The kind of one function type (`lang.md` 1.2, 2.5): as the mark before
    /// `function` states it, and with none, erased when its result is of
    /// class `ghost` or is a type and no binder is declared of a type known to
    /// be used once. A result of a class not known counts as `linear`, so the
    /// function runs.
    fn pi_kind(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        closure: &Closure,
        class: PiClass,
    ) -> Result<Kind, Refusal> {
        Ok(self
            .pi_kind_known(cx, telescope, closure, class)?
            .unwrap_or(Kind::Runs))
    }

    /// The kind of one function type as [`Walk::pi_kind`] reads it, and
    /// `None` where it reads a result of a class not known yet: an instance
    /// of its variables may make the function erased, or make it run.
    fn pi_kind_known(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        closure: &Closure,
        class: PiClass,
    ) -> Result<Option<Kind>, Refusal> {
        match class {
            PiClass::Zero => Ok(Some(Kind::Erased)),
            PiClass::Tracked => Ok(Some(Kind::Tracked)),
            PiClass::Computed => {
                let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
                let result = open(self.kernel, closure, &vars, Origin::CHECKER)?;
                let result = whnf(self.kernel, &result)?;
                // A function whose result is a type is a type former: it
                // is erased whatever its binders are (`lang.md` 1.2, 2.5).
                if matches!(result.kind(), ValueKind::Sort(..)) {
                    return Ok(Some(Kind::Erased));
                }
                if self.takes_once(cx, telescope)? {
                    return Ok(Some(Kind::Runs));
                }
                // A function that gives a function is erased where what it
                // gives is: of class `ghost` (`lang.md` 2.5).
                if let ValueKind::Pi(telescope, closure, class) = result.kind() {
                    let given = self.pi_kind_known(&inner, telescope, closure, *class)?;
                    return Ok(given.map(|kind| match kind {
                        Kind::Runs => Kind::Runs,
                        Kind::Erased | Kind::Tracked => Kind::Erased,
                    }));
                }
                Ok(match self.class_of(&inner, &result)? {
                    Class4::Zero => Some(Kind::Erased),
                    Class4::Unknown | Class4::Absent => None,
                    Class4::One | Class4::Many | Class4::Tracked | Class4::Once => Some(Kind::Runs),
                })
            }
        }
    }

    /// True when a binder of the telescope is declared of a class known to
    /// be `linear` or `tracked` (`lang.md` 1.2).
    fn takes_once(&mut self, cx: &Context, telescope: &Telescope) -> Result<bool, Refusal> {
        let list = binders(self.kernel, telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(self.kernel, telescope, binder, &vars)?;
            let class = self.field(&inner, binder, &ty)?;
            if acts(class) {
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

    /// A global that stays a head (`lang.md` 1.3, rule 2). A declared type
    /// or former has the class it writes in the place of `Type`. A call of
    /// a definition that does not reduce has the class of the sort its
    /// definition declares, as a variable has the class of its sort: the
    /// body is checked against that sort, so every value of the call is of
    /// a class the sort holds.
    fn global(&mut self, cx: &Context, id: GlobalId, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(Why::Malformed));
        };
        // A declared type written as function types that end in a sort ends
        // in that sort at any arguments, so it is read off the terms.
        if let Some(sort) = written_sort(self.kernel, decl.ty, spine) {
            return Ok(match decl.body() {
                None => of_declared_sort(sort),
                Some(_) => of_sort(sort),
            });
        }
        let ty = crate::eval::declared_type(self.kernel, id, Origin::CHECKER)?;
        let head = Value::new(ValueKind::Global(id, Few::new(), None));
        // A projection of a declared value is read as a variable is: only
        // the declared type or former itself states its class.
        let states = decl.lacks_body() && spine.iter().all(|elim| matches!(elim, Elim::App(_)));
        self.ending_sort(cx, &head, &ty, spine, states)
    }

    /// A call of a definition declared to give a `ghost Type` or a `free Type`.
    /// Its body is checked against that sort, which holds the types of that
    /// one class (`lang.md` 1.3, rule 2), so the call has that class
    /// whatever it computes to, and is not unfolded: `AllFull` of the cells
    /// of `[e; 100000]` is `ghost` without its hundred thousand fields. Inside a
    /// value held `tracked` a `ghost type` is read by its fields (`lang.md` 2.4),
    /// so there the call is read as any other. `None` for any other type.
    fn call_of_a_stated_sort(
        &mut self,
        cx: &Context,
        ty: &Value,
    ) -> Result<Option<Class4>, Refusal> {
        if self.through {
            return Ok(None);
        }
        let ValueKind::Global(id, spine, ..) = ty.kind() else {
            return Ok(None);
        };
        if !crate::eval::unfoldable(self.kernel, *id)
            || !spine.iter().all(|elim| matches!(elim, Elim::App(_)))
        {
            return Ok(None);
        }
        Ok(match self.global(cx, *id, spine)? {
            class @ (Class4::Zero | Class4::Many) => Some(class),
            _ => None,
        })
    }

    /// A call of a definition that unfolds to what does not reduce: a
    /// `match` that waits on its scrutinee, or a definition that does not
    /// unfold. It has the class of the sort the definition declares
    /// (`lang.md` 1.3, rule 2), and is read before the head is unfolded,
    /// since the `match` it leaves does not name the definition. `None` for
    /// any other type.
    fn call_that_waits(&mut self, cx: &Context, ty: &Value) -> Result<Option<Class4>, Refusal> {
        let ValueKind::Global(id, spine, ..) = ty.kind() else {
            return Ok(None);
        };
        if !crate::eval::unfoldable(self.kernel, *id) {
            return Ok(None);
        }
        let normal = whnf(self.kernel, ty)?;
        let waits = match normal.kind() {
            ValueKind::Var(_, spine) | ValueKind::Decided(_, spine) => {
                spine.iter().any(|elim| matches!(elim, Elim::Match(..)))
            }
            ValueKind::Global(head, spine, ..) => {
                spine.iter().any(|elim| matches!(elim, Elim::Match(..)))
                    || self
                        .kernel
                        .signature
                        .global(*head)
                        .is_some_and(|decl| decl.has_body())
            }
            ValueKind::Fix(..) => true,
            _ => false,
        };
        if !waits {
            return Ok(None);
        }
        self.global(cx, *id, spine).map(Some)
    }

    /// A variable at the head: the class of the sort its type ends in
    /// (`lang.md` 1.3, rule 2). A variable the context does not hold is not
    /// known.
    fn variable(&mut self, cx: &Context, lvl: Lvl, spine: &[Elim]) -> Result<Class4, Refusal> {
        let Some(ty) = cx.at_level(lvl).map(|local| local.ty.clone()) else {
            return Ok(Class4::Unknown);
        };
        self.ending_sort(cx, &Value::var(lvl), &ty, spine, false)
    }

    /// A local function that does not unfold, at the head: a call of it has
    /// the class of the sort its definition declares (`lang.md` 1.3, rule
    /// 2).
    fn local_function(
        &mut self,
        cx: &Context,
        whole: &Value,
        id: FixId,
        env: &Env,
        spine: &[Elim],
    ) -> Result<Class4, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        let ty = typing::self_name_type(env, data.telescope, data.result, PiClass::Computed);
        let head = match whole.kind() {
            ValueKind::Fix(id, env, _) => Value::new(ValueKind::Fix(*id, env.clone(), Few::new())),
            _ => return Err(self.refuse(Why::Malformed)),
        };
        self.ending_sort(cx, &head, &ty, spine, false)
    }

    /// The class of the head `head`, of type `ty`, given the eliminations of
    /// `spine` (`lang.md` 1.3, rule 2). A `match` that waits last has the
    /// class its branches share. Any other spine has the class of the sort
    /// its type ends in: a call opens the function type, a projection takes
    /// the type of that field, so `ord.less(a, b)`, with `ord: Ord(T)`, is of
    /// the class of the sort `less` gives, and `A.State` of the class of the
    /// sort of `State` (`lang.md` 4.7). A type that ends in no sort is no
    /// type family, and what stands there is stuck and not known. `states`
    /// says that the head is a declaration, whose sort states the class: any
    /// other sort only says what the type counts as.
    fn ending_sort(
        &mut self,
        cx: &Context,
        head: &Value,
        ty: &Value,
        spine: &[Elim],
        states: bool,
    ) -> Result<Class4, Refusal> {
        if let Some((Elim::Match(id, env), before)) = spine.split_last() {
            let scrutinee = self.spine_type(head, ty, before)?;
            return self.stuck_match(cx, scrutinee, *id, env);
        }
        let Some(ty) = self.spine_type(head, ty, spine)? else {
            return Ok(Class4::Unknown);
        };
        match whnf(self.kernel, &ty)?.kind() {
            ValueKind::Sort(_, sort) if states => Ok(of_declared_sort(*sort)),
            ValueKind::Sort(_, sort) => Ok(of_sort(*sort)),
            _ => Ok(Class4::Unknown),
        }
    }

    /// The type of the head `head`, of type `ty`, once it is given the
    /// eliminations of `spine`: a call gives the result of the function type
    /// at its arguments, a projection the type of that field of a tuple or a
    /// record, and a `match` its motive at what it takes apart. `None` where
    /// the type is not one an elimination reads.
    fn spine_type(
        &mut self,
        head: &Value,
        ty: &Value,
        spine: &[Elim],
    ) -> Result<Option<Value>, Refusal> {
        let at = Origin::CHECKER;
        let mut ty = ty.clone();
        let mut value = head.clone();
        for elim in spine {
            let normal = whnf(self.kernel, &ty)?;
            match elim {
                Elim::App(args) => {
                    let ValueKind::Pi(_, closure, _) = normal.kind() else {
                        return Ok(None);
                    };
                    ty = open(self.kernel, closure, args, at)?;
                    value = crate::eval::apply(self.kernel, &value, args.clone(), at)?;
                }
                Elim::Proj(field) => {
                    let Some(field_ty) = self.field_type(&normal, &value, *field)? else {
                        return Ok(None);
                    };
                    ty = field_ty;
                    value = crate::eval::project(self.kernel, &value, *field, at)?;
                }
                Elim::Match(id, env) => {
                    let Some(data) = self.kernel.store.match_data(*id) else {
                        return Err(self.refuse(Why::Malformed));
                    };
                    ty = crate::eval::eval(self.kernel, &env.push(value.clone()), data.motive)?;
                    value = crate::eval::take_apart(self.kernel, &value, *id, env, at)?;
                }
            }
        }
        Ok(Some(ty))
    }

    /// A `match` that does not reduce, standing as a type: it has the class
    /// its branches share, and where they differ it is not known and counts
    /// as `linear` (`lang.md` 1.3, rule 2). Each branch is read under the fields
    /// of its constructor and its hypotheses as variables. `scrutinee` is
    /// the type of what the `match` takes apart; where it is not the type
    /// the `match` names, nothing is known.
    ///
    /// A branch may hold the same `match` again, on a piece of what it took
    /// apart: a type function that calls itself. Such a branch is read
    /// after the others, with the `match` in it of the class they share,
    /// and has to give that class too.
    fn stuck_match(
        &mut self,
        cx: &Context,
        scrutinee: Option<Value>,
        id: MatchId,
        env: &Env,
    ) -> Result<Class4, Refusal> {
        let assumed = self.matches.iter().rev().find(|(each, _)| *each == id);
        if let Some((_, assumed)) = assumed {
            return Ok(match assumed {
                Some(class) => *class,
                None => {
                    self.again = true;
                    Class4::Zero
                }
            });
        }
        self.matches.push((id, None));
        let class = self.stuck_match_branches(cx, scrutinee, id, env);
        self.matches.pop();
        class
    }

    fn stuck_match_branches(
        &mut self,
        cx: &Context,
        scrutinee: Option<Value>,
        id: MatchId,
        env: &Env,
    ) -> Result<Class4, Refusal> {
        let Some(bodies) = self.branch_bodies(cx, scrutinee, id, env)? else {
            return Ok(Class4::Unknown);
        };
        let outer = self.again;
        let mut shared: Option<Class4> = None;
        let mut differ = false;
        // The branches that hold a `match` being read are left for later.
        let mut later = Vec::new();
        for (inner, body) in &bodies {
            self.again = false;
            let class = self.class_of(inner, body)?;
            if self.again {
                later.push((inner, body));
            } else if shared.is_some_and(|other| other != class) {
                differ = true;
            } else {
                shared = Some(class);
            }
        }
        // A branch left for later may hold a `match` further out, which
        // then reads this one again.
        self.again = outer || !later.is_empty();
        let Some(class) = shared.filter(|_| !differ) else {
            return Ok(Class4::Unknown);
        };
        if later.is_empty() {
            return Ok(class);
        }
        if let Some(entry) = self.matches.last_mut() {
            entry.1 = Some(class);
        }
        self.again = false;
        let mut same = true;
        for (inner, body) in later {
            same = self.class_of(inner, body)? == class && same;
        }
        self.again = outer || self.again;
        Ok(if same { class } else { Class4::Unknown })
    }

    /// The body of each branch of the `match` `id` that waits under `env`,
    /// the catch-all last, each with the context it stands in: `cx` with the
    /// fields of its constructor and its hypotheses as variables. Where
    /// `scrutinee`, the type of what is taken apart, does not reduce to a
    /// `type`, as `Rep(layout(T))` does not, the parameters of the `type`
    /// the `match` names stand as variables before the fields: a `match`
    /// that does not reduce reaches what each of its branches reaches,
    /// whatever it takes apart (`lang.md` 3.6). `None` where `scrutinee` is
    /// another type than the one the `match` names.
    fn branch_bodies(
        &mut self,
        cx: &Context,
        scrutinee: Option<Value>,
        id: MatchId,
        env: &Env,
    ) -> Result<Option<Vec<(Context, Value)>>, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(Why::Malformed));
        };
        let scrutinee = match scrutinee {
            Some(scrutinee) => Some(whnf(self.kernel, &scrutinee)?),
            None => None,
        };
        let read = scrutinee.as_ref().map(|scrutinee| scrutinee.kind());
        // The parameters of the `type`, and the context they stand in.
        let params = match (data.type_con, read) {
            (Some(type_con), Some(ValueKind::TypeCon(found, args, ..))) if *found == type_con => {
                let Some(former) = self.kernel.signature.type_con(type_con) else {
                    return Err(self.refuse(Why::Malformed));
                };
                let count = store.telescope_len(former.own_params) as usize;
                let Some(params) = args.get(..count) else {
                    return Err(self.refuse(Why::Malformed));
                };
                Some((cx.clone(), params.to_vec()))
            }
            (Some(_), Some(ValueKind::TypeCon(..) | ValueKind::TupleTy(..))) => {
                return Ok(None);
            }
            (Some(type_con), _) => {
                let Some(former) = self.kernel.signature.type_con(type_con) else {
                    return Err(self.refuse(Why::Malformed));
                };
                let telescope = Telescope::of_term(Env::new(), former.own_params);
                Some(open_binders(self.kernel, cx, &telescope)?)
            }
            (None, _) => None,
        };
        let mut bodies = Vec::new();
        for branch in store.branches(data.branches) {
            let (inner, branch_env) = match (branch.ctor, &params, read) {
                (Some(ctor), Some((outer, params)), _) => {
                    let Some(decl) = self.kernel.signature.ctor(ctor) else {
                        return Err(self.refuse(Why::Malformed));
                    };
                    if store.telescope(decl.own_fields).is_none() {
                        return Err(self.refuse(Why::Malformed));
                    }
                    let fields = Telescope::of_term(Env::new().extend(params), decl.own_fields);
                    let (inner, vars) = open_binders(self.kernel, outer, &fields)?;
                    let branch_env = env.extend(&vars);
                    (inner, branch_env)
                }
                (None, None, Some(ValueKind::TupleTy(fields, _))) => {
                    let (inner, vars) = open_binders(self.kernel, cx, fields)?;
                    (inner, env.extend(&vars))
                }
                _ => return Ok(None),
            };
            let hypotheses = Telescope::of_term(branch_env.clone(), branch.hypotheses);
            let (inner, proofs) = open_binders(self.kernel, &inner, &hypotheses)?;
            let body = crate::eval::eval(self.kernel, &branch_env.extend(&proofs), branch.body)?;
            bodies.push((inner, body));
        }
        if let Some(default) = data.default {
            let body = crate::eval::eval(self.kernel, env, default)?;
            bodies.push((cx.clone(), body));
        }
        Ok(Some(bodies))
    }

    /// The type of the field `field` of `value`, whose type in weak head
    /// normal form is `ty`: a field of a tuple type, or of a record, a type
    /// of one constructor, with the earlier fields read off `value`. `None`
    /// for any other type.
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
            ValueKind::TypeCon(id, args, ..) => {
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

    /// The fields of the former `id` at the arguments `args`, as a telescope
    /// over its parameters, when it is a record: one constructor, which may
    /// refine an index. The type of a field names the parameters and the
    /// fields before it and never an index (`lang.md` 2.10).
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
        let params = store.telescope_len(decl.own_params) as usize;
        let indices = store.telescope_len(decl.own_indices) as usize;
        if args.len() != params.saturating_add(indices) {
            return Ok(None);
        }
        let (Some(list), Some(given)) = (store.telescope(ctor.own_fields), args.get(..params))
        else {
            return Err(self.refuse(Why::Malformed));
        };
        let telescope = Telescope {
            env: Env::new().extend(given),
            id: ctor.own_fields,
            rest: None,
            implicit_first: false,
            made: None,
        };
        Ok(Some((telescope, list.to_vec())))
    }

    // ---- the formula of a former ----------------------------------------

    /// The formula of the former `id`, from the kernel's store of them or
    /// computed now. A former whose formula is being computed counts `ghost`
    /// where it occurs again: the class of a recursive type starts at `ghost` and
    /// is raised by its fields (`lang.md` 2.4).
    fn formula(&mut self, id: TypeConId) -> Result<Formula, Refusal> {
        let key = (id, self.through);
        if let Some((formula, reads)) = self.kernel.formulas.get(&key)
            && lus_core::read_set::replay(reads)
        {
            lus_core::read_set::note(|| lus_core::read_set::Read::TypeCon(id));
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
        let (params, ctors) = (decl.own_params, decl.ctors.clone());
        let own = self.in_progress.len();
        let outer_touched = self.touched.take();
        self.in_progress.push(id);
        let (computed, reads) =
            lus_core::read_set::capture(|| self.formula_of_ctors(id, params, &ctors));
        self.in_progress.pop();
        let touched = self.touched.take();
        // A formula that read a former further out than this one read it at
        // `ghost` before that former was known, so it is kept for this question
        // only; the outer one is told.
        let reached_out = touched.filter(|first| *first < own);
        self.touched = match (outer_touched, reached_out) {
            (Some(one), Some(other)) => Some(one.min(other)),
            (one, other) => one.or(other),
        };
        let formula = computed?;
        if reached_out.is_none() {
            self.kernel.formulas.insert(key, (formula.clone(), reads));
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
                .and_then(|decl| store.telescope(decl.own_fields))
                .map(<[Binder]>::to_vec)
            else {
                return Err(self.refuse(Why::Malformed));
            };
            let mut inner = cx.clone();
            let mut values = vars.clone();
            for (place, binder) in fields.iter().enumerate() {
                let ty = crate::eval::eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
                let part = self.field_formula(&inner, binder.written, &ty, count)?;
                parts.push(match waits(&part) {
                    true => Formula::Field {
                        ctor,
                        place,
                        params: count,
                    },
                    false => part,
                });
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
        let count = self.kernel.store.telescope_len(decl.own_params) as usize;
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
        if let Some(class) = self.call_that_waits(cx, ty)? {
            return Ok(Formula::Constant(class));
        }
        let ty = whnf(self.kernel, ty)?;
        let param = |lvl: Lvl| (lvl.0 as usize) < params;
        match ty.kind() {
            ValueKind::Var(lvl, spine) if spine.is_empty() && param(*lvl) => {
                // A parameter of `ghost Type` or `free Type` is that class at every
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
            ValueKind::TypeCon(id, args, ..) => {
                let inner = self.formula(*id)?;
                self.substitute(cx, &inner, args, params)
            }
            ValueKind::Pi(telescope, closure, PiClass::Computed) => {
                let list = binders(self.kernel, telescope, Origin::CHECKER)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                let mut taken = Vec::with_capacity(list.len());
                for binder in &list {
                    let binder_ty = binder_type(self.kernel, telescope, binder, &vars)?;
                    taken.push(self.field_formula(&inner, binder.written, &binder_ty, params)?);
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
                    parts.push(self.field_formula(&inner, binder.written, &field, params)?);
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
            // A parameter with a projection or a call after it is a type
            // only at the instance.
            ValueKind::Var(lvl, _) if param(*lvl) => Ok(Formula::Instance),
            _ => Ok(Formula::Constant(self.class_of(cx, &ty)?)),
        }
    }

    /// The formula of an inner former's instance, `inner` at `arguments`, as a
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
            Formula::Marked { class, held } => {
                let class = self.substitute(cx, class, args, params)?;
                let held = self.held(|walk| walk.substitute(cx, held, args, params))?;
                simplify(Formula::Marked {
                    class: Box::new(class),
                    held: Box::new(held),
                })
            }
            // The inner field is read where the outer former is given.
            Formula::Field { .. } | Formula::Instance => Formula::Instance,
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

    /// The class a formula gives at the arguments `arguments`, which stand in `cx`.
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
                    if acts(class) {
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
            Formula::Marked { class, held } => {
                let class = self.evaluate(cx, class, args)?;
                let held = match class {
                    Class4::Zero => self.held(|walk| walk.evaluate(cx, held, args))?,
                    other => other,
                };
                Ok(read_tracked(class, held))
            }
            Formula::Field {
                ctor,
                place,
                params,
            } => match args.get(..*params) {
                Some(given) => self.field_at(cx, *ctor, *place, given),
                None => Err(self.refuse(Why::Malformed)),
            },
            // Every part read at the instance stands in a field.
            Formula::Instance => Ok(Class4::Unknown),
        }
    }

    /// The class of the field at `place` of `ctor`, with the parameters of
    /// its former given: each field before it is a local, of its type at
    /// those parameters, as the fields of a record are read (`lang.md` 1.3,
    /// rule 2).
    ///
    /// # Cost
    ///
    /// One evaluation of the type of each field up to `place`, and one
    /// [`Walk::field`] of the last.
    ///
    /// # Mirrors
    ///
    /// `lus_core::class::Walk::class` of an applied `type`, whose fields it
    /// reads at the arguments (`lang.md` 1.3).
    ///
    /// # Called by
    ///
    /// `Walk::evaluate_at`.
    fn field_at(
        &mut self,
        cx: &Context,
        ctor: CtorId,
        place: usize,
        given: &[Value],
    ) -> Result<Class4, Refusal> {
        let store = self.kernel.store;
        let Some(fields) = self
            .kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| store.telescope(decl.own_fields))
            .map(<[Binder]>::to_vec)
        else {
            return Err(self.refuse(Why::Malformed));
        };
        let mut inner = cx.clone();
        let mut values = given.to_vec();
        for (at, binder) in fields.iter().enumerate() {
            let ty = crate::eval::eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
            if at == place {
                return self.field(&inner, binder, &ty);
            }
            values.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Err(self.refuse(Why::Malformed))
    }
}

/// True when a formula holds a part that is read only at the instance.
///
/// # Cost
///
/// One walk of the formula.
///
/// # Called by
///
/// `Walk::formula_of_ctors`.
fn waits(formula: &Formula) -> bool {
    match formula {
        Formula::Instance => true,
        Formula::Constant(_) | Formula::Param(_) | Formula::Field { .. } => false,
        Formula::Max(parts) => parts.iter().any(waits),
        Formula::Runs(inner) | Formula::Former(_, inner) | Formula::Tagged(inner) => waits(inner),
        Formula::Takes(taken, otherwise) => taken.iter().any(waits) || waits(otherwise),
        Formula::Marked { class, held } => waits(class) || waits(held),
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
        // A binder of a class that never acts decides nothing. One known to
        // be used once is kept: whether it acts is the signature's to say,
        // where the formula is evaluated.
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
        // A mark on a type whose class no argument changes is read once.
        Formula::Marked { class, held } => match (simplify(*class), simplify(*held)) {
            (Formula::Constant(class), Formula::Constant(held)) => {
                Formula::Constant(read_tracked(class, held))
            }
            (Formula::Constant(class), _) if class != Class4::Zero => {
                Formula::Constant(read_tracked(class, class))
            }
            (class, held) => Formula::Marked {
                class: Box::new(class),
                held: Box::new(held),
            },
        },
        other => other,
    }
}

/// The formulas of the formers asked about so far, by former and by whether
/// a `ghost type` is read by its fields, as inside a value held `tracked`.
pub type Formulas = BTreeMap<(TypeConId, bool), (Formula, lus_core::read_set::Kept)>;

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Class4; 7] = [
        Class4::Zero,
        Class4::One,
        Class4::Many,
        Class4::Tracked,
        Class4::Unknown,
        Class4::Absent,
        Class4::Once,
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
        // `free` and a class not known make one that may be `linear` or `free`.
        assert_eq!(Many.join(Unknown), Unknown);
        // Bytes beside a token are in the program and used once.
        assert_eq!(Many.join(Class4::Tracked), One);
        // What is not in the program stays out of it beside a token or a
        // fact, and is in it beside bytes.
        assert_eq!(Class4::Absent.join(Class4::Tracked), Class4::Tracked);
        assert_eq!(Class4::Absent.join(Zero), Class4::Absent);
        assert_eq!(Class4::Absent.join(Many), Unknown);
    }

    /// A type is known to be used once when a field of it is, whatever its
    /// other fields stand for (`lang.md` 1.3, rule 2).
    #[test]
    fn a_token_beside_a_class_not_known_is_known_to_be_used_once() {
        use Class4::{Absent, Many, Once, One, Tracked, Unknown, Zero};
        // `(a: T, access: Access(at, value))` with `T: Type`.
        assert_eq!(Unknown.join(Tracked), Once);
        // With `T: tracked Type` nothing of it is in the program.
        assert_eq!(Absent.join(Tracked), Tracked);
        // Bytes beside it put it in the program.
        assert_eq!(Once.join(Many), One);
        assert_eq!(Once.join(Unknown), Once);
        assert_eq!(Once.join(Zero), Once);
        // Under a tag it is in the program.
        assert_eq!(Once.tagged(), One);
        assert_eq!(Once.counted(), Class::One);
        for class in ALL {
            let once = matches!(class, One | Tracked | Once);
            assert_eq!(class.known_once(), once, "{class:?}");
        }
    }

    /// The table of `lang.md` 2.4, row by row: the class a value is held at
    /// on the left, the class of the field across, as `free`, `linear`, `tracked`,
    /// `ghost`.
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

    #[test]
    fn a_class_not_known_counts_as_owned() {
        assert_eq!(Class4::Unknown.counted(), Class::One);
        assert_eq!(Class4::Zero.counted(), Class::Zero);
        assert_eq!(Class4::Many.counted(), Class::Many);
        assert_eq!(Class4::Tracked.counted(), Class::Tracked);
        // What is not in the program whatever it is counts as a token.
        assert_eq!(Class4::Absent.counted(), Class::Tracked);
        for class in ALL {
            let known = !matches!(class, Class4::Unknown | Class4::Absent | Class4::Once);
            assert_eq!(class.known().is_some(), known, "{class:?}");
        }
    }

    #[test]
    fn a_marked_type_holds_the_types_its_mark_names() {
        use Class4::{Many, One, Unknown, Zero};
        let fits_all = |sort| ALL.iter().filter(|class| fits(**class, sort)).count();
        assert_eq!(fits_all(SortClass::Any), 7);
        assert!(fits(Zero, SortClass::Zero) && !fits(Many, SortClass::Zero));
        // A copyable value may be used once, so `linear Type` holds `free` types.
        assert!(fits(One, SortClass::One) && fits(Many, SortClass::One));
        // Everything fits `linear Type` but a ghost: a class not known fits it,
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
        // What is used once and may be in the program counts as `linear`.
        assert!(fits(Class4::Once, SortClass::One));
        assert!(!fits(Class4::Once, SortClass::Many));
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
    use crate::value::few;

    use lus_core::check::CheckInfo;
    use lus_core::ids::{GlobalId, TermId};
    use lus_core::signature::GlobalKind;
    use lus_core::term::{Term, Unfold};
    use lus_core::testing::Builder;

    use crate::eval::eval;
    use crate::value::Env;

    /// The declarations the rules speak of.
    struct Fx {
        b: Builder,
        u64: GlobalId,
        token: GlobalId,
        nat: TypeConId,
        zero: lus_core::ids::CtorId,
        succ: lus_core::ids::CtorId,
        option: TypeConId,
    }

    impl Fx {
        fn new() -> Fx {
            let mut b = Builder::new();
            // u64 = FixedInteger(.Unsigned, .Bits64), as `fixed_integers.lus` has it;
            // extern Token: linear Type;
            let u64 = b.integers();
            let sort = b.sort_of(SortClass::One);
            let token = declare(&mut b, "Token", sort);
            // Natural = type Natural { zero; succ(pred: Natural); };
            let nat = b.declare_type("Natural", &[], &[]);
            let zero = b.declare_ctor(nat, "zero", &[], &[]);
            let nat_ty = b.type_con(nat);
            let pred = b.written(Written::None, "predecessor", nat_ty);
            let succ = b.declare_ctor(nat, "successor", &[pred], &[]);
            // Option = type (T: Type) { none; some(value: T); };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let option = b.declare_type("Option", &[t], &[]);
            let _ = b.declare_ctor(option, "none", &[], &[]);
            let t_in_value = b.var(0);
            let value = b.written(Written::None, "value", t_in_value);
            let _ = b.declare_ctor(option, "some", &[value], &[]);
            Fx {
                b,
                u64,
                token,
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
        // A result that is a type or of class `ghost` makes a family or a lemma.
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
    }

    #[test]
    fn a_function_whose_result_is_a_variable_is_a_code_address() {
        // `function (T: free Type, x: T) -> T` and the same over `T: Type`: the
        // result is a variable, and the function type is `free` whatever its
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
    fn a_type_has_the_class_of_its_fields_at_its_arguments() {
        let mut fx = Fx::new();
        let nat = fx.b.type_con(fx.nat);
        // `Natural` is raised by its fields from `ghost`, and `predecessor` is a `Natural`.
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
                let ty = Value::new(ValueKind::type_con(former, Few::new()));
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
        // `less(a, b)` with `less: function (a: u64, b: u64) -> ghost Type`, and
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

    /// `pick = function (n: Natural) -> sort { match n { zero => on_zero,
    /// succ(p) => on_succ } }`, and `pick(n)` under `n: Natural`.
    fn pick(fx: &mut Fx, sort: SortClass, on_zero: TermId, on_succ: TermId) -> (TermId, TermId) {
        let nat = fx.b.type_con(fx.nat);
        let n = fx.b.written(Written::None, "n", nat);
        let sort = fx.b.sort_of(sort);
        let pick_ty = fx.b.pi(&[n], sort);
        let scrutinee = fx.b.var(0);
        let motive = fx.b.sort();
        let arms = [(fx.zero, on_zero), (fx.succ, on_succ)];
        let body = fx.b.match_on(scrutinee, fx.nat, motive, &arms);
        let pick_value = fx.b.lam(&[n], body);
        let pick = fx.b.define("pick", pick_ty, pick_value);
        let head = fx.b.global(pick);
        let variable = fx.b.var(0);
        (nat, fx.b.app(head, &[variable]))
    }

    #[test]
    fn a_call_that_does_not_reduce_has_the_class_of_the_sort_it_declares() {
        // The call stays a `match` on `n`. Its branches are both `u64`, and
        // the sort the definition declares is what the call is read by.
        for (sort, class) in [
            (SortClass::Any, Class4::Unknown),
            (SortClass::One, Class4::Unknown),
            (SortClass::Many, Class4::Many),
            (SortClass::Tracked, Class4::Absent),
            (SortClass::Zero, Class4::Zero),
        ] {
            let mut fx = Fx::new();
            let (on_zero, on_succ) = (fx.u64_ty(), fx.u64_ty());
            let (nat, stuck) = pick(&mut fx, sort, on_zero, on_succ);
            assert_eq!(fx.class_under(&[nat], stuck), class, "{sort:?}");
            // As the field of a type it is read the same way.
            let field = fx.b.written(Written::None, "f", stuck);
            let holder = fx.b.tuple_ty(&[field]);
            assert_eq!(fx.class_under(&[nat], holder), class, "{sort:?}");
        }
    }

    #[test]
    fn a_call_that_reduces_has_the_class_of_what_it_gives() {
        // `pick(zero)` is `u64`, whatever sort `pick` declares.
        let mut fx = Fx::new();
        let (on_zero, on_succ) = (fx.u64_ty(), fx.token_ty());
        let (_, stuck) = pick(&mut fx, SortClass::Any, on_zero, on_succ);
        let Some(Term::App(head, _)) = fx.b.store.term(stuck) else {
            panic!("the call is an application");
        };
        let zero = fx.b.ctor(fx.zero);
        let reduced = fx.b.app(head, &[zero]);
        assert_eq!(fx.class(reduced), Class4::Many);
    }

    #[test]
    fn a_definition_that_does_not_unfold_has_the_class_of_the_sort_it_declares() {
        for (sort, class) in [
            (SortClass::Any, Class4::Unknown),
            (SortClass::Many, Class4::Many),
            (SortClass::Tracked, Class4::Absent),
        ] {
            let mut fx = Fx::new();
            let u64 = fx.u64_ty();
            let x = fx.b.written(Written::None, "x", u64);
            let sort = fx.b.sort_of(sort);
            let ty = fx.b.pi(&[x], sort);
            let body = fx.u64_ty();
            let value = fx.b.lam(&[x], body);
            let name = "sealed";
            let sealed =
                fx.b.declare_global(name, ty, Some(value), Unfold::Opaque, GlobalKind::Def);
            let head = fx.b.global(sealed);
            let one = fx.b.u64_lit(1);
            let call = fx.b.app(head, &[one]);
            assert_eq!(fx.class(call), class);
        }
    }

    #[test]
    fn a_match_that_does_not_reduce_has_the_class_its_branches_share() {
        // `match n { zero => on_zero, successor(p) => on_succ }` under `n: Natural`.
        let stuck = |fx: &mut Fx, on_zero: TermId, on_succ: TermId| {
            let nat = fx.b.type_con(fx.nat);
            let scrutinee = fx.b.var(0);
            let motive = fx.b.sort();
            let arms = [(fx.zero, on_zero), (fx.succ, on_succ)];
            let matched = fx.b.match_on(scrutinee, fx.nat, motive, &arms);
            fx.class_under(&[nat], matched)
        };
        let mut fx = Fx::new();
        let (word, other) = (fx.u64_ty(), fx.u64_ty());
        assert_eq!(stuck(&mut fx, word, other), Class4::Many);
        let (token, other) = (fx.token_ty(), fx.token_ty());
        assert_eq!(stuck(&mut fx, token, other), Class4::One);
        // Branches that differ leave it not known: it counts as `linear`.
        let (word, token) = (fx.u64_ty(), fx.token_ty());
        assert_eq!(stuck(&mut fx, word, token), Class4::Unknown);
        let (word, nat) = (fx.u64_ty(), fx.b.type_con(fx.nat));
        assert_eq!(stuck(&mut fx, word, nat), Class4::Unknown);
        // A branch reads the fields of its constructor: under `successor(predecessor)`
        // the type `Option(Natural)` is of class `ghost`, as `Natural` is under `zero`.
        let nat = fx.b.type_con(fx.nat);
        let inner = fx.b.type_con(fx.nat);
        let option = fx.option_of(inner);
        assert_eq!(stuck(&mut fx, nat, option), Class4::Zero);
    }

    #[test]
    fn a_type_function_that_calls_itself_has_the_class_its_other_branches_share() {
        // `F = function (k: Natural) -> Type { match k { zero => u64, successor(p) =>
        // <again> } }`, a local function, at a variable `n`: `again` is
        // `F(p)`, or `Option(F(p))`.
        for nested in [false, true] {
            let mut fx = Fx::new();
            let nat = fx.b.type_con(fx.nat);
            let k = fx.b.written(Written::None, "k", nat);
            let sort = fx.b.sort();
            // Under `k`, `F` and then `p`.
            let itself = fx.b.var(1);
            let pred = fx.b.var(0);
            let again = fx.b.app(itself, &[pred]);
            let again = if nested { fx.option_of(again) } else { again };
            let scrutinee = fx.b.var(1);
            let motive = fx.b.sort();
            let on_zero = fx.u64_ty();
            let arms = [(fx.zero, on_zero), (fx.succ, again)];
            let body = fx.b.match_on(scrutinee, fx.nat, motive, &arms);
            let local = fx.b.fix("F", &[k], sort, body, Unfold::Transparent);
            let n = fx.b.var(0);
            let call = fx.b.app(local, &[n]);
            assert_eq!(fx.class_under(&[nat], call), Class4::Many, "{nested}");
        }
    }

    #[test]
    fn a_branch_of_a_match_is_read_under_the_fields_it_binds() {
        // `Family = type { family(State: c Type) }`, and `match f {
        // family(State) => State }` under `f: Family`: the branch gives the
        // field, a variable of the sort the constructor declares.
        for (sort, class) in [
            (SortClass::Many, Class4::Many),
            (SortClass::Tracked, Class4::Absent),
            (SortClass::Any, Class4::Unknown),
        ] {
            let mut fx = Fx::new();
            let sort = fx.b.sort_of(sort);
            let state = fx.b.erased("State", sort);
            let family = fx.b.declare_type("Family", &[], &[]);
            let only = fx.b.declare_ctor(family, "family", &[state], &[]);
            let family_ty = fx.b.type_con(family);
            let scrutinee = fx.b.var(0);
            let motive = fx.b.sort();
            let field = fx.b.var(0);
            let matched = fx.b.match_on(scrutinee, family, motive, &[(only, field)]);
            assert_eq!(fx.class_under(&[family_ty], matched), class);
        }
    }

    #[test]
    fn a_projection_to_a_field_of_a_marked_sort_has_the_class_the_sort_says() {
        // `A.State` with `A: Family` and `State: c Type` (`lang.md` 4.7), on
        // a variable, on a declared value and on a definition that does not
        // unfold.
        for (sort, class) in [
            (SortClass::Many, Class4::Many),
            (SortClass::Tracked, Class4::Absent),
            (SortClass::Zero, Class4::Zero),
            (SortClass::One, Class4::Unknown),
            (SortClass::Any, Class4::Unknown),
        ] {
            let mut fx = Fx::new();
            let sort = fx.b.sort_of(sort);
            let state = fx.b.erased("State", sort);
            let family = fx.b.declare_type("Family", &[], &[]);
            let only = fx.b.declare_ctor(family, "family", &[state], &[]);
            let family_ty = fx.b.type_con(family);
            let variable = fx.b.var(0);
            let of_variable = fx.b.proj(variable, 0, "State");
            assert_eq!(fx.class_under(&[family_ty], of_variable), class);
            let declared = declare(&mut fx.b, "a", family_ty);
            let declared = fx.b.global(declared);
            let of_declared = fx.b.proj(declared, 0, "State");
            assert_eq!(fx.class(of_declared), class);
            let head = fx.b.ctor(only);
            let u64 = fx.u64_ty();
            let value = fx.b.app(head, &[u64]);
            let name = "sealed";
            let sealed = fx.b.declare_global(
                name,
                family_ty,
                Some(value),
                Unfold::Opaque,
                GlobalKind::Def,
            );
            let sealed = fx.b.global(sealed);
            let of_sealed = fx.b.proj(sealed, 0, "State");
            assert_eq!(fx.class(of_sealed), class);
        }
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
        // A field of class `ghost` is no runtime field: `free type` stands on a
        // type whose structural class is `ghost`, as `Decision` does.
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
                ty = Value::new(ValueKind::type_con(fx.option, few![ty]));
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

    /// `(a: T, access: Heap)` with `T: Type` is `linear` where `T` is in the
    /// program and `tracked` where it is not, and holds a token at every `T`
    /// (`lang.md` 1.3, rule 2).
    #[test]
    fn a_tuple_of_a_variable_and_a_token_is_known_to_be_used_once() {
        for (sort, class) in [
            (SortClass::Any, Class4::Once),
            (SortClass::One, Class4::Once),
            (SortClass::Tracked, Class4::Tracked),
            (SortClass::Zero, Class4::Tracked),
            (SortClass::Many, Class4::One),
        ] {
            let mut t = Tokens::new();
            let sort = t.b.sort_of(sort);
            let variable = t.b.var(0);
            let a = t.b.written(Written::None, "a", variable);
            let access = t.b.written(Written::None, "access", t.heap_ty);
            let pair = t.b.tuple_ty(&[a, access]);
            assert_eq!(classes(&t, &[sort], pair).0, class);
            assert!(class.known_once());
        }
        // A variable alone, and its option, are not: `T` may be copied.
        let mut t = Tokens::new();
        let sort = t.b.sort();
        let variable = t.b.var(0);
        let option = t.option_of(variable);
        assert!(!classes(&t, &[sort], option).0.known_once());
    }

    /// A function that takes or gives a type known to be used once takes or
    /// gives a value used once, whether or not the class of the type is
    /// known (rule 6 of `lang.md` 1.3).
    #[test]
    fn a_result_known_to_be_used_once_makes_a_function_one_that_gives_once() {
        let mut t = Tokens::new();
        let sort = t.b.sort();
        let variable = t.b.erased("T", sort);
        let of_variable = t.b.var(0);
        let x = t.b.written(Written::None, "x", of_variable);
        let in_result = t.b.var(1);
        let again = t.b.written(Written::None, "x", in_result);
        let token = t.b.written(Written::None, "token", t.heap_ty);
        let pair = t.b.tuple_ty(&[again, token]);
        // function (T: Type, x: T) -> (x: T, token: Heap)
        let gives = t.b.pi(&[variable, x], pair);
        // function (T: Type, p: (x: T, token: Heap)) -> u64
        let in_pair = t.b.var(0);
        let field = t.b.written(Written::None, "x", in_pair);
        let pair = t.b.tuple_ty(&[field, token]);
        let p = t.b.written(Written::None, "p", pair);
        let takes = t.b.pi(&[variable, p], t.u64_ty);
        // function (T: Type, x: T) -> Option(T)
        let option = t.option_of(in_result);
        let open = t.b.pi(&[variable, x], option);
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&t.b.store, &t.b.signature, &info);
        let mut once = |ty: TermId| {
            eval(&mut kernel, &Env::new(), ty)
                .and_then(|ty| takes_or_gives_once(&mut kernel, &ty))
                .ok()
        };
        assert_eq!(once(gives), Some(true));
        assert_eq!(once(takes), Some(true));
        assert_eq!(once(open), Some(false));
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
        // A binder declared `linear` makes it run too.
        let thread = t.b.written(Written::None, "t", t.thread_ty);
        let waits = t.b.pi(&[thread], t.fact_ty);
        assert_eq!(class(&t, waits), Class4::Many);
        // A function to a type is erased whatever it takes.
        let sort = t.b.sort();
        let former = t.b.pi(&[thread], sort);
        assert_eq!(class(&t, former), Class4::Zero);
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
            // A function whose result is a type is erased whatever its
            // binders are.
            (t.b.pi(&[heap], sort), Some(Kind::Erased)),
            (
                t.b.pi_of(&[word], t.u64_ty, PiClass::Zero),
                Some(Kind::Erased),
            ),
            // A result of a class not known counts as `linear`.
            (t.b.pi(&[variable], of_variable), Some(Kind::Runs)),
            (t.fact_ty, Some(Kind::Erased)),
            (t.u64_ty, Some(Kind::Runs)),
        ];
        // A function that gives a tracked function gives a value of class
        // `ghost`, so it is erased.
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
