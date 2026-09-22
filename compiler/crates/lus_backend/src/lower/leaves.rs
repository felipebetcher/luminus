//! Leaves and layout of a closed type: the runtime types a value of it is made
//! of, and how it sits in memory as a C struct (`lang.md` 5). This is where
//! the variant of a type of two constructors or more and the struct of a
//! record are made, once for each closed type, and where a type with no
//! layout is found (LUS6002).
//!
//! **What exists.** A field of a constructor or of a tuple type exists when
//! its mark is `1` or `*` and its type has a size (`lang.md` 3.3), judged with
//! the parameters of the type given and the fields before it as variables.
//! Only a field that exists has leaves; the others are gone at runtime
//! (`lang.md` 5: "`0` fields and fields of no size have no representation").
//!
//! **The three shapes with no layout** (`lang.md` 5): a type stuck on an
//! erased value, a `Type` that a field binds, and a type that holds a value
//! of itself by value. The last is found while the leaves are computed: a
//! type met again inside its own fields, not behind a `Ptr`, would hold
//! itself.
//!
//! **The fields before a field are variables**, so the type of a field that
//! mentions one of them is open. It has leaves all the same, which do not
//! depend on the variables. An open type has no [`TypeKey`], so its answer is
//! not kept, and a variant or a struct it needs is kept by what it holds.
//!
//! **Names.** A variant and a struct are named as their type prints, and a
//! constructor as it is declared. A text the runtime IR cannot write as a name
//! is rewritten by [`rewrite_name`], and a name that is taken gets `_N`
//! appended, `N` the number of the type's key, until it is free.

use std::collections::BTreeMap;

use lus_core::check::nosize::no_size;
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{CtorId, Lvl, Mark, Name, TelescopeId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::Binder;
use lus_core::value::{Elim, Env, Head, Value};

use super::types::TypeKeys;
use super::{NoLayout, TypeKey};
use crate::rir::build::{BuildError, Builder, is_name};
use crate::rir::{CtorDef, Lay, LayoutId, Ty, VariantId};

/// How many types may be nested inside one another, by value, while the
/// leaves of one are computed. A checked program nests as deep as it was
/// written, and a written type is not this deep; the bound keeps the walk off
/// the end of the stack whatever the program says.
const MAX_NESTING: usize = 256;

/// How many times one type former may stand on the stack of types being laid
/// out, each time at another type. Only a former whose fields name it at a
/// type that grows with each step can reach this, like `Nest(T)` holding a
/// `Nest(Pair(T))`: a value of it would hold ever larger values of itself.
const MAX_SAME_FORMER: usize = 64;

/// Why a type has no leaves or no layout, or why the question could not be
/// answered.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LeafError {
    /// The type has no layout, for this reason (LUS6002, `lang.md` 5).
    NoLayout(NoLayout),
    /// The core refused to evaluate, force, compare or quote the type. A
    /// checked program never gives this.
    Core(CoreError),
    /// The builder refused a variant or a struct. The names this module makes
    /// are always names, so this is a defect too.
    Build(BuildError),
    /// The type is in a shape a checked program cannot give it.
    Internal(&'static str),
}

impl LeafError {
    /// True for every error but `NoLayout`: a defect of the compiler and not
    /// a fault of the program (LUS9003).
    pub fn is_internal(&self) -> bool {
        !matches!(self, LeafError::NoLayout(_))
    }
}

impl From<CoreError> for LeafError {
    fn from(error: CoreError) -> Self {
        LeafError::Core(error)
    }
}

impl From<BuildError> for LeafError {
    fn from(error: BuildError) -> Self {
        LeafError::Build(error)
    }
}

impl From<NoLayout> for LeafError {
    fn from(why: NoLayout) -> Self {
        LeafError::NoLayout(why)
    }
}

/// The leaves and the layout of every closed type the lowering asks about,
/// with the table of closed types and the builder of the program they go
/// into. It owns both, since every variant and every struct it makes is
/// named by a key of that table and goes into that program.
#[derive(Default)]
pub struct Leaves {
    keys: TypeKeys,
    builder: Builder,
    /// The leaves of each closed type, once computed.
    leaves: BTreeMap<TypeKey, Vec<Ty>>,
    /// Why a closed type has no layout, once found.
    refused: BTreeMap<TypeKey, NoLayout>,
    /// The variant of each closed type of two constructors or more.
    variants: BTreeMap<TypeKey, VariantId>,
    /// What a place in memory of each closed type holds.
    lays: BTreeMap<TypeKey, Lay>,
    /// For each closed record, the number of each field among the fields
    /// that exist.
    indices: BTreeMap<TypeKey, Vec<Option<u32>>>,
    /// The variants of open types, by the name of the former and what each
    /// constructor holds.
    open_variants: BTreeMap<OpenVariant, VariantId>,
    /// The structs of open records, by the name of the former and the fields.
    open_structs: BTreeMap<(String, Vec<Lay>), LayoutId>,
    /// The types whose leaves are being computed, outermost first: the
    /// former, when it is one, and the key, when the type is closed.
    stack: Vec<(Option<TypeConId>, Option<TypeKey>)>,
}

/// A variant of an open type, as it is kept: the name of its former, then
/// the name and the leaves of each constructor.
type OpenVariant = (String, Vec<(String, Vec<Ty>)>);

/// What every step of the walk reads: the core, the graph of levels that
/// conversion writes to, and the text of a name.
struct Ask<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
}

/// One field of a record or of a constructor, opened.
struct Field {
    /// Its type, forced, under the variables of the fields before it.
    ty: Value,
    /// How many variables are in scope around its type.
    depth: Lvl,
    /// True when it is there at runtime: marked `1` or `*` and of a type
    /// with a size.
    exists: bool,
}

/// What a type is made of, read from its head.
enum Shape {
    /// One scalar.
    Scalar(Ty),
    /// A tuple type, or a type of one constructor: its fields in order.
    Record {
        former: Option<TypeConId>,
        fields: Vec<Field>,
    },
    /// A type of two constructors or more: the fields of each.
    Variant {
        former: TypeConId,
        ctors: Vec<(CtorId, Vec<Field>)>,
    },
}

impl Leaves {
    /// A table with no type and an empty program.
    pub fn new() -> Self {
        Leaves::default()
    }

    /// A table that starts from the closed types another step interned
    /// already, so that both number them alike.
    pub fn with_keys(keys: TypeKeys) -> Self {
        Leaves {
            keys,
            ..Leaves::default()
        }
    }

    /// The table of closed types.
    pub fn keys(&self) -> &TypeKeys {
        &self.keys
    }

    /// The table of closed types, to intern a type of an instance in it.
    pub fn keys_mut(&mut self) -> &mut TypeKeys {
        &mut self.keys
    }

    /// The program being built, with every variant and struct made so far.
    pub fn builder(&self) -> &Builder {
        &self.builder
    }

    /// The program being built, to add functions and symbols to it.
    pub fn builder_mut(&mut self) -> &mut Builder {
        &mut self.builder
    }

    /// The table of closed types and the builder, once the walk is done.
    pub fn into_parts(self) -> (TypeKeys, Builder) {
        (self.keys, self.builder)
    }

    /// The leaves of a closed type: `[]` for a type with no size, one leaf
    /// for a scalar, a function type or a variant, and the leaves of each
    /// field that exists for a record. `names` gives the text of a name.
    pub fn leaves_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.leaves_at(&mut ask, Lvl(0), ty)
    }

    /// What a place in memory of a closed type holds: its one leaf, or the
    /// struct of a record of more leaves, with nested records nested. A type
    /// with no size has none, and the answer is `NoLayout::NoSize`.
    pub fn lay_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        ty: &Value,
    ) -> Result<Lay, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.lay_at(&mut ask, Lvl(0), ty)
    }

    /// The number of field `field` of a closed record among the fields that
    /// exist, which is the field of its struct that `FieldAddr` names. `None`
    /// when that field does not exist, or when the type is no record.
    pub fn field_index(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        record: &Value,
        field: u32,
    ) -> Result<Option<u32>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        // A record with no layout has no struct to address into.
        self.leaves_at(&mut ask, Lvl(0), record)?;
        let forced = force(ask.cx, record.clone())?;
        let key = self.key_of(&mut ask, &forced)?;
        let cached = key.and_then(|key| self.indices.get(&key).cloned());
        let table = match cached {
            Some(table) => table,
            None => {
                let Shape::Record { fields, .. } = self.shape(&mut ask, Lvl(0), &forced)? else {
                    return Ok(None);
                };
                let table = numbered(&fields);
                if let Some(key) = key {
                    self.indices.insert(key, table.clone());
                }
                table
            }
        };
        Ok(table.get(field as usize).copied().flatten())
    }

    // ---- leaves ------------------------------------------------------------

    /// The leaves of a type under `depth` variables.
    fn leaves_at(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        if self.stack.len() >= MAX_NESTING {
            return Err(LeafError::Internal("a type is nested too deep to lay out"));
        }
        let forced = force(ask.cx, ty.clone())?;
        // A stuck type is refused before its size is asked: the size judgment
        // reads the head of a `match` stuck on an axiom value as if it were
        // the axiom type, and no answer about a stuck type is one to build on.
        if let Some(why) = stuck(ask, depth, &forced)? {
            return Err(why.into());
        }
        if no_size(ask.cx, ask.levels, depth, &forced, &[], &[])?.is_yes() {
            return Ok(Vec::new());
        }
        let key = self.key_of(ask, &forced)?;
        if let Some(key) = key {
            if let Some(found) = self.leaves.get(&key) {
                return Ok(found.clone());
            }
            if let Some(why) = self.refused.get(&key) {
                return Err(why.clone().into());
            }
        }
        let outermost = self.stack.is_empty();
        let result = self.compute_leaves(ask, depth, &forced, key);
        if let Some(key) = key {
            match &result {
                Ok(found) => {
                    self.leaves.insert(key, found.clone());
                }
                // A refusal found inside another type may name that type, so
                // only the answer asked from outside is kept.
                Err(LeafError::NoLayout(why)) if outermost => {
                    self.refused.insert(key, why.clone());
                }
                Err(_) => {}
            }
        }
        result
    }

    /// The leaves of a forced type with a size that no table holds yet.
    fn compute_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        forced: &Value,
        key: Option<TypeKey>,
    ) -> Result<Vec<Ty>, LeafError> {
        match self.shape(ask, depth, forced)? {
            Shape::Scalar(ty) => Ok(vec![ty]),
            Shape::Record { former, fields } => {
                self.enter(former, key)?;
                let found = self.fields_leaves(ask, &fields);
                self.stack.pop();
                found
            }
            Shape::Variant { former, ctors } => {
                self.enter(Some(former), key)?;
                let found = self.ctors_leaves(ask, ctors);
                self.stack.pop();
                let id = self.make_variant(ask, former, key, found?)?;
                Ok(vec![Ty::Variant(id)])
            }
        }
    }

    /// The leaves of every field that exists, in order.
    fn fields_leaves(&mut self, ask: &mut Ask<'_>, fields: &[Field]) -> Result<Vec<Ty>, LeafError> {
        let mut leaves = Vec::new();
        for field in fields.iter().filter(|field| field.exists) {
            leaves.extend(self.leaves_at(ask, field.depth, &field.ty)?);
        }
        Ok(leaves)
    }

    /// The leaves of each constructor's fields that exist.
    fn ctors_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        ctors: Vec<(CtorId, Vec<Field>)>,
    ) -> Result<Vec<(CtorId, Vec<Ty>)>, LeafError> {
        let mut found = Vec::with_capacity(ctors.len());
        for (ctor, fields) in ctors {
            found.push((ctor, self.fields_leaves(ask, &fields)?));
        }
        Ok(found)
    }

    /// Puts a record or a variant on the stack of types being laid out, or
    /// says that it holds itself (`lang.md` 5): the same closed type met
    /// again, an open type of a former met again, or a former met at ever
    /// other types.
    fn enter(&mut self, former: Option<TypeConId>, key: Option<TypeKey>) -> Result<(), LeafError> {
        if let Some(former) = former {
            let again = match key {
                Some(key) => self.stack.iter().any(|(_, had)| *had == Some(key)),
                None => self.stack.iter().any(|(had, _)| *had == Some(former)),
            };
            let times = self
                .stack
                .iter()
                .filter(|(had, _)| *had == Some(former))
                .count();
            if again || times >= MAX_SAME_FORMER {
                return Err(NoLayout::HoldsItself(former).into());
            }
        }
        self.stack.push((former, key));
        Ok(())
    }

    // ---- layout ------------------------------------------------------------

    /// What a place in memory of a type under `depth` variables holds.
    fn lay_at(&mut self, ask: &mut Ask<'_>, depth: Lvl, ty: &Value) -> Result<Lay, LeafError> {
        let leaves = self.leaves_at(ask, depth, ty)?;
        match leaves.as_slice() {
            [] => return Err(NoLayout::NoSize.into()),
            [one] => return Ok(Lay::Leaf(*one)),
            _ => {}
        }
        let forced = force(ask.cx, ty.clone())?;
        let key = self.key_of(ask, &forced)?;
        if let Some(lay) = key.and_then(|key| self.lays.get(&key)) {
            return Ok(*lay);
        }
        // Only a record has more than one leaf: a variant is one.
        let Shape::Record { former, fields } = self.shape(ask, depth, &forced)? else {
            return Err(LeafError::Internal(
                "a type of more than one leaf is not a record",
            ));
        };
        let mut lays = Vec::new();
        for field in fields.iter().filter(|field| field.exists) {
            lays.push(self.lay_at(ask, field.depth, &field.ty)?);
        }
        let id = match key {
            Some(key) => {
                let text = self.keys.text(ask.cx, ask.names, key);
                let name = self.free_name(&text, key.index());
                self.builder.struct_layout(&name, &lays)?
            }
            None => {
                let base = former_text(ask, former)?;
                let entry = (base.clone(), lays.clone());
                match self.open_structs.get(&entry) {
                    Some(id) => *id,
                    None => {
                        let number = count(self.builder.program().layouts.len());
                        let name = self.free_name(&base, number);
                        let id = self.builder.struct_layout(&name, &lays)?;
                        self.open_structs.insert(entry, id);
                        id
                    }
                }
            }
        };
        let lay = Lay::Struct(id);
        if let Some(key) = key {
            self.lays.insert(key, lay);
        }
        Ok(lay)
    }

    // ---- the shape of a type -------------------------------------------------

    /// What a forced type with a size is made of. A stuck type was refused
    /// before this is asked.
    fn shape(&mut self, ask: &mut Ask<'_>, depth: Lvl, forced: &Value) -> Result<Shape, LeafError> {
        match forced {
            Value::Rigid(Head::Global(id), spine) => {
                let builtins = *ask.cx.signature().builtins();
                if builtins.u64_type == Some(*id) && spine.is_empty() {
                    return Ok(Shape::Scalar(Ty::I64));
                }
                if builtins.str_type == Some(*id) && spine.is_empty() {
                    return Ok(Shape::Scalar(Ty::Ptr));
                }
                // `Ptr(T)` is one word whatever `T` is, so `T` is not looked
                // into, and a record may hold the address of its own type.
                if builtins.ptr == Some(*id)
                    && let [Elim::App(args)] = spine.as_slice()
                    && args.len() == 1
                {
                    return Ok(Shape::Scalar(Ty::Ptr));
                }
                Err(LeafError::Internal(
                    "an extern type that the backend has no layout for",
                ))
            }
            Value::Pi(_) => Ok(Shape::Scalar(Ty::Code)),
            Value::TupleTy(closure, _) => {
                let fields =
                    self.open_fields(ask, closure.telescope, closure.env.clone(), depth)?;
                Ok(Shape::Record {
                    former: None,
                    fields,
                })
            }
            Value::TypeCon(id, args) => self.inductive(ask, depth, *id, args),
            _ => Err(LeafError::Internal(
                "a value that is no type stands as a type",
            )),
        }
    }

    /// The shape of a `type` applied to its parameters and its indices.
    fn inductive(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        id: TypeConId,
        args: &[Value],
    ) -> Result<Shape, LeafError> {
        let decl = ask.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let (params, indices, ctors) = (decl.params, decl.indices, decl.ctors.clone());
        let store = ask.cx.store();
        let params = store.telescope_len(params) as usize;
        if args.len() != params.saturating_add(store.telescope_len(indices) as usize) {
            return Err(LeafError::Internal(
                "a type former that is not given every argument",
            ));
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
        let under_params = Env::empty().extend(given);
        let mut opened = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let fields = ask
                .cx
                .signature()
                .ctor(ctor)
                .ok_or(CoreError::BadId)?
                .fields;
            let fields = self.open_fields(ask, fields, under_params.clone(), depth)?;
            opened.push((ctor, fields));
        }
        if opened.len() >= 2 {
            return Ok(Shape::Variant {
                former: id,
                ctors: opened,
            });
        }
        match opened.pop() {
            Some((_, fields)) => Ok(Shape::Record {
                former: Some(id),
                fields,
            }),
            // A type with no constructor has no size, and was answered before.
            None => Err(LeafError::Internal(
                "a type with no constructor was asked for its layout",
            )),
        }
    }

    /// Every field of a telescope, its type evaluated in `env` extended by a
    /// variable for each field before it, the first at `depth`.
    ///
    /// `check/memory.rs::fields_of` says which fields have a cell, which is
    /// the same test, but it reads no constructor of a type of two or more
    /// and none that refines an index, and it gives no type for a field that
    /// mentions an earlier one. Leaves are needed for all three.
    fn open_fields(
        &mut self,
        ask: &mut Ask<'_>,
        telescope: TelescopeId,
        env: Env,
        depth: Lvl,
    ) -> Result<Vec<Field>, LeafError> {
        let binders: Vec<Binder> = ask
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = env;
        let mut fields = Vec::with_capacity(binders.len());
        for (place, binder) in binders.into_iter().enumerate() {
            let under = Lvl(depth.0.saturating_add(count(place)));
            let ty = force(ask.cx, eval(ask.cx, &env, binder.ty)?)?;
            // A field that binds a `Type` is erased (`lang.md` 1.3 rule 3),
            // and a type with such a field has no layout (`lang.md` 5): what
            // the value holds would depend on a type that is not there.
            if matches!(ty, Value::Sort(_)) {
                return Err(NoLayout::TypeInAField.into());
            }
            let exists = binder.mark != Mark::Erased
                && !no_size(ask.cx, ask.levels, under, &ty, &[], &[])?.is_yes();
            fields.push(Field {
                ty,
                depth: under,
                exists,
            });
            env = env.push(Value::var(under));
        }
        Ok(fields)
    }

    // ---- variants and names --------------------------------------------------

    /// The variant of a type of two constructors or more, made the first time
    /// it is asked for.
    fn make_variant(
        &mut self,
        ask: &mut Ask<'_>,
        former: TypeConId,
        key: Option<TypeKey>,
        ctors: Vec<(CtorId, Vec<Ty>)>,
    ) -> Result<VariantId, LeafError> {
        if let Some(id) = key.and_then(|key| self.variants.get(&key)) {
            return Ok(*id);
        }
        let mut defs: Vec<CtorDef> = Vec::with_capacity(ctors.len());
        for (ctor, fields) in ctors {
            let decl = ask.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
            let (text, number) = ((ask.names)(decl.name), decl.number);
            let mut name = as_name(&text);
            while defs.iter().any(|def| def.name == name) {
                name = format!("{name}_{number}");
            }
            defs.push(CtorDef { name, fields });
        }
        match key {
            Some(key) => {
                let text = self.keys.text(ask.cx, ask.names, key);
                let name = self.free_name(&text, key.index());
                let id = self.builder.variant(&name, defs)?;
                self.variants.insert(key, id);
                Ok(id)
            }
            None => {
                let base = former_text(ask, Some(former))?;
                let held = defs
                    .iter()
                    .map(|def| (def.name.clone(), def.fields.clone()))
                    .collect();
                let entry = (base.clone(), held);
                if let Some(id) = self.open_variants.get(&entry) {
                    return Ok(*id);
                }
                let number = count(self.builder.program().variants.len());
                let name = self.free_name(&base, number);
                let id = self.builder.variant(&name, defs)?;
                self.open_variants.insert(entry, id);
                Ok(id)
            }
        }
    }

    /// A name for a variant or a struct from the text of its type: the text
    /// itself when it is a name, rewritten when not, and `_N` appended while
    /// another variant or struct has it.
    fn free_name(&self, text: &str, number: u32) -> String {
        let mut name = as_name(text);
        while self.type_name_taken(&name) {
            name = format!("{name}_{number}");
        }
        name
    }

    /// True when a variant or a struct of the program has this name: the
    /// two share one namespace in the text form.
    fn type_name_taken(&self, name: &str) -> bool {
        let program = self.builder.program();
        program.variants.iter().any(|variant| variant.name == name)
            || program.layouts.iter().any(|layout| layout.name == name)
    }

    /// The key of a closed type, or `None` for a type that mentions a
    /// variable, which is how the type of a field that mentions an earlier
    /// field stands.
    ///
    /// A type whose full normal form has no end has no key either: the
    /// normal form of `half(nat(x))`, in the result of `half_u64`, unfolds
    /// the recursive call inside the `match` stuck on `nat(x)` again and
    /// again. Such a type is laid out as an open one is, since what it holds
    /// never depends on that call.
    fn key_of(&mut self, ask: &mut Ask<'_>, forced: &Value) -> Result<Option<TypeKey>, LeafError> {
        match self.keys.key(ask.cx, ask.levels, forced) {
            Ok(key) => Ok(Some(key)),
            Err(CoreError::Malformed | CoreError::TooDeep) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }
}

/// Why a forced type is stuck and has no layout, or `None` when it is not
/// stuck (`lang.md` 5). A type is stuck when a `match` or a field waits on a
/// value, when it is a call of a definition that does not reduce, or when it
/// is a variable: the variable of a field that binds a `Type`.
fn stuck(ask: &mut Ask<'_>, depth: Lvl, forced: &Value) -> Result<Option<NoLayout>, LeafError> {
    let Value::Rigid(head, spine) = forced else {
        if let Value::Flex(..) = forced {
            return Err(LeafError::Internal("an unknown is left in a type"));
        }
        return Ok(None);
    };
    let waits = spine
        .iter()
        .any(|elim| matches!(elim, Elim::Match(..) | Elim::Proj(..)));
    let stuck = match head {
        // A bare variable in a type stands for a `Type` a field binds.
        Head::Var(_) if spine.is_empty() => return Ok(Some(NoLayout::TypeInAField)),
        Head::Var(_) | Head::Fix(..) | Head::Decided(_) => true,
        Head::Global(id) => {
            let decl = ask.cx.signature().global(*id).ok_or(CoreError::BadId)?;
            waits || decl.kind == GlobalKind::Def
        }
    };
    if !stuck {
        return Ok(None);
    }
    let term = quote(ask.cx, depth, forced, QuoteMode::Folded)?;
    Ok(Some(NoLayout::StuckOnErased(term)))
}

/// The number of each field among the fields that exist, `None` for a field
/// that does not.
fn numbered(fields: &[Field]) -> Vec<Option<u32>> {
    let mut next = 0u32;
    fields
        .iter()
        .map(|field| {
            field.exists.then(|| {
                let number = next;
                next = next.saturating_add(1);
                number
            })
        })
        .collect()
}

/// The name of a type former as declared, or `tuple` for a tuple type: what
/// an open type is named after, since it has no key to print.
fn former_text(ask: &Ask<'_>, former: Option<TypeConId>) -> Result<String, LeafError> {
    match former {
        Some(id) => {
            let decl = ask.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            Ok((ask.names)(decl.name))
        }
        None => Ok("tuple".to_string()),
    }
}

/// The text itself when the text form can write it as a name, and
/// [`rewrite_name`] of it when not.
fn as_name(text: &str) -> String {
    if is_name(text) {
        text.to_string()
    } else {
        rewrite_name(text)
    }
}

/// Makes a name of the text form out of the text of a type: every run of
/// characters that are not ASCII letters, digits or `_` becomes one `_`, and
/// none is left at either end; `t_` goes in front of a text that is then empty
/// or starts with a digit, and `_` after one of the words that name a leaf
/// type (`i64`, `ptr`, `code`, `int`). So `Option(u64)` is `Option_u64` and
/// `Vec(u64, nil)` is `Vec_u64_nil`.
pub fn rewrite_name(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut gap = false;
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if gap && !out.is_empty() {
                out.push('_');
            }
            gap = false;
            out.push(ch);
        } else {
            gap = true;
        }
    }
    if out.is_empty() || out.starts_with(|ch: char| ch.is_ascii_digit()) {
        out.insert_str(0, "t_");
    }
    if !is_name(&out) {
        out.push('_');
    }
    out
}

/// A length as a `u32`. A program never holds more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_is_kept_as_it_is() {
        assert_eq!(as_name("Dec"), "Dec");
        assert_eq!(as_name("some"), "some");
    }

    #[test]
    fn the_text_of_a_type_is_rewritten_into_a_name() {
        assert_eq!(rewrite_name("Option(u64)"), "Option_u64");
        assert_eq!(rewrite_name("Vec(u64, nil)"), "Vec_u64_nil");
        assert_eq!(rewrite_name("Option(Option(u64))"), "Option_Option_u64");
        assert_eq!(
            rewrite_name("tuple (* a: u64, * b: Ptr(u64))"),
            "tuple_a_u64_b_Ptr_u64"
        );
        assert_eq!(rewrite_name("Dec(Eq(u64, 1, 2))"), "Dec_Eq_u64_1_2");
    }

    #[test]
    fn a_rewritten_name_is_always_a_name() {
        for text in [
            "", "()", "1", "(1, 2)", "int", "ptr", "i64", "code", "é", "_",
        ] {
            let name = rewrite_name(text);
            assert!(is_name(&name), "{text:?} gave {name:?}");
        }
        assert_eq!(rewrite_name(""), "t_");
        assert_eq!(rewrite_name("(1, 2)"), "t_1_2");
        assert_eq!(rewrite_name("int"), "int_");
    }

    #[test]
    fn a_taken_name_gets_the_number_of_its_key() {
        let mut leaves = Leaves::new();
        let first = leaves.free_name("Option(u64)", 3);
        assert_eq!(first, "Option_u64");
        let made = leaves.builder_mut().struct_layout(&first, &[]);
        assert!(made.is_ok());
        assert_eq!(leaves.free_name("Option(u64)", 3), "Option_u64_3");
        assert_eq!(leaves.free_name("Option_u64", 5), "Option_u64_5");
    }

    #[test]
    fn only_a_refusal_is_a_fault_of_the_program() {
        assert!(!LeafError::NoLayout(NoLayout::NoSize).is_internal());
        assert!(LeafError::Core(CoreError::BadId).is_internal());
        assert!(LeafError::Internal("test").is_internal());
    }

    #[test]
    fn fields_are_numbered_among_those_that_exist() {
        let field = |exists| Field {
            ty: Value::U64(0),
            depth: Lvl(0),
            exists,
        };
        let fields = [field(true), field(false), field(true), field(false)];
        assert_eq!(numbered(&fields), vec![Some(0), None, Some(1), None]);
    }
}
