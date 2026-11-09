//! The value of a binding that a branch refines, read as the constructor of
//! the branch (`lang.md` 2.6, 2.7).
//!
//! A binding is its value, and inside a branch that takes it apart it is the
//! constructor of the branch. Where the value computes to a constructor the
//! two agree already. Where it computes to none, a call stuck on a variable,
//! the branch defines the name, and the value the name was bound to is that
//! constructor too. The core writes a binding as its value wherever a type
//! names it, so a type of the body can hold the value where a term of the
//! body holds the name. Conversion reads the value as the constructor where
//! the two meet: [`read`] is what it compares again when the two sides
//! differ.

use lus_term::ids::{DecidedId, FixId, GlobalId, Lvl, Origin};
use lus_term::store::Terms;

use crate::eval::{self, enter, leave, replay};
use crate::value::{Elim, Few, Spine, Value, ValueKind};
use crate::{Kernel, Refusal};

/// A binding a branch being typed refines, whose value computes to no
/// constructor.
#[derive(Clone, Debug)]
pub(crate) struct Bound {
    /// The value it was bound to, as it was evaluated and in weak head
    /// normal form: a type of the body holds the one or the other.
    pub(crate) forms: [Value; 2],
    /// The constructor applied to the fields of the branch.
    pub(crate) taken: Value,
    /// The depth of the context of the branch. A comparison under fewer
    /// variables is in a closed scope of its own, the type of a global or the
    /// goal of a hole, whose variables are not those of the branch.
    pub(crate) depth: Lvl,
}

/// `value` with each part that is the value of a binding a branch refines
/// read as the constructor of that branch, under `depth` variables, or
/// `None` where it holds no such part. Only what conversion compares by its
/// parts is read: a closure is compared by its body, which conversion reads
/// in its turn.
///
/// # Cost
///
/// One walk of the parts of `value` that conversion compares by their parts,
/// stopping at closures, with one comparison of each part against each
/// binding a branch refines.
pub(crate) fn read<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_kind(kernel, depth, value);
    leave(kernel);
    found
}

fn read_kind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    use ValueKind as V;
    match value.kind() {
        V::Var(_, spine)
        | V::Global(_, spine, ..)
        | V::Fix(_, _, spine)
        | V::Decided(_, spine, _) => {
            if let Some(found) = refined(kernel, depth, value)? {
                return Ok(Some(found));
            }
            let Some(made) = read_spine(kernel, depth, spine)? else {
                return Ok(None);
            };
            Ok(with_spine(value, made))
        }
        V::TypeCon(id, args, instance) => Ok(read_values(kernel, depth, args)?
            .map(|made| Value::new(V::TypeCon(*id, made, instance.clone())))),
        V::Ctor(id, args, instance) => match read_values(kernel, depth, args)? {
            Some(made) => {
                eval::make_ctor(kernel, *id, made, instance.clone(), Origin::CHECKER).map(Some)
            }
            None => Ok(None),
        },
        V::Tuple(fields) => {
            Ok(read_values(kernel, depth, fields)?.map(|made| Value::new(V::Tuple(made))))
        }
        V::Array(elem, len) => {
            let made_elem = read(kernel, depth, elem)?;
            let made_len = read(kernel, depth, len)?;
            if made_elem.is_none() && made_len.is_none() {
                return Ok(None);
            }
            Ok(Some(Value::new(V::Array(
                made_elem.unwrap_or_else(|| elem.clone()),
                made_len.unwrap_or_else(|| len.clone()),
            ))))
        }
        _ => Ok(None),
    }
}

/// What a value stuck at its head starts with.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Head {
    Var(Lvl),
    Global(GlobalId),
    Fix(FixId),
    Decided(DecidedId),
}

fn head_of(value: &Value) -> Option<(Head, &Spine)> {
    match value.kind() {
        ValueKind::Var(lvl, spine) => Some((Head::Var(*lvl), spine)),
        ValueKind::Global(id, spine, ..) => Some((Head::Global(*id), spine)),
        ValueKind::Fix(id, _, spine) => Some((Head::Fix(*id), spine)),
        ValueKind::Decided(id, spine, _) => Some((Head::Decided(*id), spine)),
        _ => None,
    }
}

/// `value`, of the head of one bound value and a spine that starts as that
/// value's does, read as the constructor of its branch with the rest of the
/// spine run on it. A call is asked as it stands and in weak head normal
/// form, since the value of a binding may be either. The innermost branch
/// is asked first.
fn refined<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let mut shapes = vec![value.clone()];
    if eval::reducible(kernel, value) {
        let normal = eval::whnf(kernel, value)?;
        if !normal.same(value) {
            shapes.push(normal);
        }
    }
    let bound = kernel.cache.bound_values.clone();
    for each in bound.iter().rev() {
        if depth < each.depth {
            continue;
        }
        for shape in &shapes {
            if let Some(found) = starts_with(kernel, depth, shape, each)? {
                return Ok(Some(found));
            }
        }
    }
    Ok(None)
}

/// `shape` read as the constructor of the branch of `each`, where it is the
/// value of that binding with more of a spine run on it.
fn starts_with<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    shape: &Value,
    each: &Bound,
) -> Result<Option<Value>, Refusal> {
    let Some((head, spine)) = head_of(shape) else {
        return Ok(None);
    };
    for form in &each.forms {
        let Some((form_head, form_spine)) = head_of(form) else {
            continue;
        };
        let length = form_spine.len();
        if form_head != head || length > spine.len() {
            continue;
        }
        let before = spine.get(..length).unwrap_or(&[]);
        let Some(start) = with_spine(shape, before.iter().cloned().collect()) else {
            continue;
        };
        if is_value(kernel, depth, &start, form)? {
            let rest = spine.get(length..).unwrap_or(&[]);
            return replay(kernel, each.taken.clone(), rest, Origin::CHECKER).map(Some);
        }
    }
    Ok(None)
}

/// Whether `start` converts with `form`, the bound values read as they are.
fn is_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    start: &Value,
    form: &Value,
) -> Result<bool, Refusal> {
    as_they_are(kernel, |kernel| {
        crate::conv::conv(kernel, depth, start, form)
    })
}

/// What `run` gives with every value read as it is. A decided hole is read
/// so: its problem is the one the checker read, where a binding is its value
/// and the hypothesis of the branch says which constructor it is (`lang.md`
/// 2.6, 3.1).
///
/// # Cost
///
/// That of `run`, and two writes of a flag.
pub(crate) fn as_they_are<S: Terms, T>(
    kernel: &mut Kernel<'_, S>,
    run: impl FnOnce(&mut Kernel<'_, S>) -> T,
) -> T {
    let before = kernel.cache.reading_bound;
    kernel.cache.reading_bound = true;
    let found = run(kernel);
    kernel.cache.reading_bound = before;
    found
}

/// `value`, a value stuck at its head, with `spine` in place of its own.
fn with_spine(value: &Value, spine: Spine) -> Option<Value> {
    let kind = match value.kind() {
        ValueKind::Var(lvl, _) => ValueKind::Var(*lvl, spine),
        ValueKind::Global(id, _, instance) => ValueKind::Global(*id, spine, instance.clone()),
        ValueKind::Fix(id, env, _) => ValueKind::Fix(*id, env.clone(), spine),
        ValueKind::Decided(id, _, at) => ValueKind::Decided(*id, spine, at.clone()),
        _ => return None,
    };
    Some(Value::new(kind))
}

fn read_values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    values: &[Value],
) -> Result<Option<Few<Value>>, Refusal> {
    let mut made: Option<Few<Value>> = None;
    for (number, value) in values.iter().enumerate() {
        if let Some(found) = read(kernel, depth, value)? {
            let list = made.get_or_insert_with(|| values.iter().cloned().collect());
            if let Some(slot) = list.get_mut(number) {
                *slot = found;
            }
        }
    }
    Ok(made)
}

fn read_spine<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    spine: &Spine,
) -> Result<Option<Spine>, Refusal> {
    let mut made: Option<Spine> = None;
    for (number, elim) in spine.iter().enumerate() {
        let Elim::App(args) = elim else {
            continue;
        };
        if let Some(found) = read_values(kernel, depth, args)? {
            let list = made.get_or_insert_with(|| spine.iter().cloned().collect());
            if let Some(slot) = list.get_mut(number) {
                *slot = Elim::App(found);
            }
        }
    }
    Ok(made)
}
