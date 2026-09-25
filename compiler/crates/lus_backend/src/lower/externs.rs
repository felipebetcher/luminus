//! The externs the backend knows: each one that `lang.md` 5 calls an
//! instruction is written in place with the size of its type filled in, and
//! every other extern reached at runtime is a C symbol that receives the
//! leaves of its runtime arguments.
//!
//! **Two steps.** A call of an extern is lowered in two steps, because the
//! function being built borrows the program that the table of leaves owns,
//! and the table may add a variant, a struct or a symbol to that program:
//!
//! 1. [`Externs::plan`], while no function is open, asks the table of leaves
//!    about every type the call needs and declares every symbol and variant
//!    it uses. It gives a [`Plan`], which holds ids only.
//! 2. [`Plan::emit`], with the function open, writes the instructions into
//!    it and gives the leaves of the result as a [`Lowered`].
//!
//! The signatures the lowering of a body calls:
//!
//! ```text
//! Externs::new(cx: &Cx, global_name: &dyn Fn(GlobalId) -> String) -> Externs
//! Externs::row(&self, id: GlobalId) -> Option<Row>
//! Externs::plan(&mut self, cx: &mut Cx, levels: &mut LevelGraph,
//!               names: &dyn Fn(Name) -> String, leaves: &mut Leaves,
//!               call: &ExternCall<'_>) -> Result<Plan, LowerError>
//! Plan::emit(&self, function: &mut FunctionBuilder<'_>, at: BlockId,
//!            args: &[Vec<ValueId>]) -> Result<Lowered, LowerError>
//! ```
//!
//! **Recognition.** An extern is in the table when it is the one of the
//! library: the operators through the `Builtins` of the signature, the others
//! by their qualified name (`memory.read`), each resolved once for the whole
//! program to its `GlobalId`. An extern that a program declares in a module of
//! its own is a symbol, whatever its name: `read` of another module is a C
//! function called `read`.
//!
//! **Arguments.** A call gives one [`ExternArg`] for each binder of the
//! extern, erased ones included, and at `emit` one list of leaves for each,
//! empty for an argument that is `Erased` or `Empty`. A `Type` argument is
//! given as a value, since `T` in `read(T, ..)` decides what is loaded.
//!
//! **Variants.** A decision (`Dec`) and an `Option` are the variants that the
//! table of leaves makes for the result type at this call, so a value of the
//! result is the same variant everywhere in the program. The overflow of
//! `add_checked` and `mul_checked`, and the test of `malloc`'s address
//! against null, need variants of their own shape (constructor 0 is the sum
//! or the equality), which `Option` of the prelude does not have: its first
//! constructor is `none`. The table declares those two once per program and
//! turns their answer into the program's `Option` with a switch.
//!
//! **Facts.** `add_u64`, `sub_u64` and `succ_u64` carry `no_wrap`: the erased
//! argument of each is a proof that the result fits (`lang.md` 2.12). `at`
//! carries no `in_bounds`, since its type holds no bound; the fact is left to
//! a later step that reads the permission. The product of `move_array` is
//! not marked either.

use std::collections::BTreeMap;

use lus_core::eval::{Cx, force};
use lus_core::ids::{GlobalId, Lvl, Name, Origin};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::value::Value;

use super::LowerError;
use super::erase::Presence;
use super::leaves::{LeafError, Leaves};
use crate::rir::build::{BuildError, Builder, FunctionBuilder, is_name};
use crate::rir::{
    BlockId, CArg, CType, CtorDef, End, Lay, LayoutId, Op, SymbolId, Ty, ValueId, VariantId,
};

/// How deep structs may nest in a record that is loaded or stored. The table
/// of leaves refuses a type that holds itself, so this only keeps the walk
/// bounded whatever the program holds.
const MAX_STRUCT_DEPTH: usize = 256;

/// One extern of the table: an instruction of `lang.md` 5, or one of the
/// symbols of the library that the backend declares itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Row {
    /// `lt_u64(a, b)`: `Less`.
    LtU64,
    /// `eq_u64(a, b)`: `Equal`.
    EqU64,
    /// `eq_ptr(T, a, b)`: `Equal` on two addresses.
    EqPtr,
    /// `add_u64(a, b, _)`: `Add` with `no_wrap`.
    AddU64,
    /// `succ_u64(x, _)`: `Add` of 1 with `no_wrap`.
    SuccU64,
    /// `sub_u64(a, b, _)`: `Sub` with `no_wrap`.
    SubU64,
    /// `half_u64(x)`: a shift right by one.
    HalfU64,
    /// `add_u64_checked(a, b)`: `AddChecked`, then the program's `Option`.
    AddU64Checked,
    /// `null(T)`: the null address.
    Null,
    /// `cast_ptr(A, B, p)`: the address itself.
    CastPtr,
    /// `at(T, base, i)`: `ElemAddr`.
    At,
    /// `read(T, ptr, ..)`: a load of each leaf.
    Read,
    /// `write(T, ptr, _, value)`: a store of each leaf.
    Write,
    /// `take_cell(T, ptr, ..)`: as `read`.
    TakeCell,
    /// `alloc_cell(T, heap)`: `malloc` of the size of `T`.
    AllocCell,
    /// `alloc_array(T, heap, count)`: `malloc` of the checked product.
    AllocArray,
    /// `free_cell(..)`: `free`.
    FreeCell,
    /// `free_array(..)`: `free`.
    FreeArray,
    /// `move_array(..)`: `memmove` of the product.
    MoveArray,
    /// `puts(world, text)`: the C symbol `puts`.
    Puts,
    /// `exit(world, status)`: the C symbol `exit`, and the block ends.
    Exit,
}

impl Row {
    /// Every row, in order.
    pub const ALL: [Row; 21] = [
        Row::LtU64,
        Row::EqU64,
        Row::EqPtr,
        Row::AddU64,
        Row::SuccU64,
        Row::SubU64,
        Row::HalfU64,
        Row::AddU64Checked,
        Row::Null,
        Row::CastPtr,
        Row::At,
        Row::Read,
        Row::Write,
        Row::TakeCell,
        Row::AllocCell,
        Row::AllocArray,
        Row::FreeCell,
        Row::FreeArray,
        Row::MoveArray,
        Row::Puts,
        Row::Exit,
    ];

    /// The qualified name of the extern in the library.
    pub fn qualified_name(self) -> &'static str {
        match self {
            Row::LtU64 => "machine.lt_u64",
            Row::EqU64 => "machine.eq_u64",
            Row::EqPtr => "memory.eq_ptr",
            Row::AddU64 => "machine.add_u64",
            Row::SuccU64 => "machine.succ_u64",
            Row::SubU64 => "machine.sub_u64",
            Row::HalfU64 => "machine.half_u64",
            Row::AddU64Checked => "machine.add_u64_checked",
            Row::Null => "memory.null",
            Row::CastPtr => "memory.cast_ptr",
            Row::At => "memory.at",
            Row::Read => "memory.read",
            Row::Write => "memory.write",
            Row::TakeCell => "memory.take_cell",
            Row::AllocCell => "memory.alloc_cell",
            Row::AllocArray => "memory.alloc_array",
            Row::FreeCell => "memory.free_cell",
            Row::FreeArray => "memory.free_array",
            Row::MoveArray => "memory.move_array",
            Row::Puts => "effects.puts",
            Row::Exit => "effects.exit",
        }
    }

    /// How many binders the extern has, erased ones included.
    pub fn arity(self) -> usize {
        match self {
            Row::HalfU64 | Row::Null => 1,
            Row::LtU64
            | Row::EqU64
            | Row::SuccU64
            | Row::AddU64Checked
            | Row::AllocCell
            | Row::Puts
            | Row::Exit => 2,
            Row::EqPtr | Row::AddU64 | Row::SubU64 | Row::CastPtr | Row::At | Row::AllocArray => 3,
            Row::Write | Row::TakeCell => 4,
            Row::FreeCell => 5,
            Row::Read | Row::FreeArray => 6,
            Row::MoveArray => 8,
        }
    }

    /// True for the operators the signature names through its `Builtins`.
    fn builtin(self, cx: &Cx, id: GlobalId) -> bool {
        let builtins = cx.signature().builtins();
        let named = match self {
            Row::LtU64 => builtins.lt_u64,
            Row::EqU64 => builtins.eq_u64,
            Row::AddU64 => builtins.add_u64,
            Row::SubU64 => builtins.sub_u64,
            Row::HalfU64 => builtins.half_u64,
            _ => return false,
        };
        named == Some(id)
    }

    /// True for the rows found through `Builtins` and never by name.
    fn has_builtin(self) -> bool {
        matches!(
            self,
            Row::LtU64 | Row::EqU64 | Row::AddU64 | Row::SubU64 | Row::HalfU64
        )
    }
}

/// One argument of a call of an extern, as the lowering of a body has it.
#[derive(Clone, Debug)]
pub struct ExternArg {
    /// What the binder is at runtime at this call.
    pub presence: Presence,
    /// The binder's type at this call, evaluated under the instance.
    pub ty: Value,
    /// The argument itself, when it is a type: `T` of `read(T, ..)`. The table
    /// reads nothing else of it, so `None` is fine for any other argument.
    pub value: Option<Value>,
}

/// A call of an extern in a runtime position, with what the table needs to
/// know of it before any instruction is written.
#[derive(Clone, Copy, Debug)]
pub struct ExternCall<'a> {
    /// The extern.
    pub extern_id: GlobalId,
    /// Where the call is written, for the errors.
    pub origin: Origin,
    /// How many variables are in scope at the call, for printing a type.
    pub depth: Lvl,
    /// One entry for each binder of the extern, in order.
    pub args: &'a [ExternArg],
    /// The result type at this call.
    pub result: &'a Value,
}

/// What a call of an extern lowered to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lowered {
    /// The leaves of the result, in order.
    pub leaves: Vec<ValueId>,
    /// The block that is open after the call: the one the call stood in, or
    /// the block where the branches of an allocation meet again.
    pub block: BlockId,
    /// True when the call ended its block, as `exit` does, so nothing may
    /// follow it.
    pub ended: bool,
}

/// The table of externs of one program: which extern is which row, and the
/// symbols and variants the table declared in the program.
#[derive(Clone, Default, Debug)]
pub struct Externs {
    /// The externs of the library, by their global.
    rows: BTreeMap<GlobalId, Row>,
    /// Every C symbol declared, by its name.
    symbols: BTreeMap<String, SymbolId>,
    /// The result of a checked operation: constructor 0 holds the value,
    /// constructor 1 is the overflow.
    checked: Option<VariantId>,
    /// The result of the test of an address against null: constructor 0
    /// when they are equal.
    test: Option<VariantId>,
}

/// One of the fixed C symbols the table calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fixed {
    Malloc,
    Free,
    Memmove,
    Puts,
    Exit,
}

impl Fixed {
    /// The name and the C types: `malloc(size_t) -> void *`, `free(void *)`,
    /// `memmove(void *, const void *, size_t) -> void *`, `puts(const char *)
    /// -> int`, `exit(int)`.
    fn signature(self) -> (&'static str, Vec<CType>, Option<CType>) {
        let word = CType::Leaf(Ty::I64);
        let address = CType::Leaf(Ty::Ptr);
        match self {
            Fixed::Malloc => ("malloc", vec![word], Some(address)),
            Fixed::Free => ("free", vec![address], None),
            Fixed::Memmove => ("memmove", vec![address, address, word], Some(address)),
            Fixed::Puts => ("puts", vec![address], Some(CType::Int)),
            Fixed::Exit => ("exit", vec![CType::Int], None),
        }
    }
}

impl Externs {
    /// Finds the externs of the library among the globals of the signature.
    /// `global_name` gives the qualified name of a global, `module.name`.
    pub fn new(cx: &Cx, global_name: &dyn Fn(GlobalId) -> String) -> Externs {
        let signature = cx.signature();
        let mut rows = BTreeMap::new();
        for index in 0..signature.global_count() {
            let id = GlobalId::new(index);
            let is_extern = signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Extern);
            if !is_extern {
                continue;
            }
            let found = Row::ALL.iter().copied().find(|row| {
                if row.has_builtin() {
                    row.builtin(cx, id)
                } else {
                    global_name(id) == row.qualified_name()
                }
            });
            if let Some(row) = found {
                rows.insert(id, row);
            }
        }
        Externs {
            rows,
            ..Externs::default()
        }
    }

    /// The row of an extern, or `None` when it is a symbol.
    pub fn row(&self, id: GlobalId) -> Option<Row> {
        self.rows.get(&id).copied()
    }

    /// The symbol a C name was declared as, if the table declared it.
    pub fn symbol(&self, name: &str) -> Option<SymbolId> {
        self.symbols.get(name).copied()
    }

    /// Decides what a call of an extern lowers to, asking the table of leaves
    /// about its types and declaring the symbols and variants it uses. No
    /// function of the program may be open while this runs.
    pub fn plan(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        leaves: &mut Leaves,
        call: &ExternCall<'_>,
    ) -> Result<Plan, LowerError> {
        let mut ask = Ask {
            cx,
            levels,
            names,
            leaves,
            call,
        };
        let kind = match self.row(call.extern_id) {
            Some(row) => {
                if call.args.len() != row.arity() {
                    return Err(
                        ask.internal("a call of an extern with the wrong number of arguments")
                    );
                }
                self.plan_row(&mut ask, row)?
            }
            None => self.plan_symbol(&mut ask)?,
        };
        Ok(Plan {
            kind,
            origin: call.origin,
            args: call.args.len(),
        })
    }

    /// The plan of a row of the table.
    fn plan_row(&mut self, ask: &mut Ask<'_, '_>, row: Row) -> Result<Kind, LowerError> {
        Ok(match row {
            Row::LtU64 => Kind::Less {
                a: 0,
                b: 1,
                dec: ask.decision()?,
            },
            Row::EqU64 => Kind::Equal {
                a: 0,
                b: 1,
                dec: ask.decision()?,
            },
            Row::EqPtr => Kind::Equal {
                a: 1,
                b: 2,
                dec: ask.decision()?,
            },
            Row::AddU64 => Kind::Add { a: 0, b: 1 },
            Row::SuccU64 => Kind::Succ { x: 0 },
            Row::SubU64 => Kind::Sub { a: 0, b: 1 },
            Row::HalfU64 => Kind::Half { x: 0 },
            Row::AddU64Checked => {
                let option = ask.option(Ty::I64)?;
                let checked = self.checked(ask)?;
                Kind::AddChecked {
                    a: 0,
                    b: 1,
                    checked,
                    option,
                }
            }
            Row::Null => Kind::Null,
            Row::CastPtr => Kind::Same { from: 2 },
            Row::At => Kind::At {
                base: 1,
                index: 2,
                of: ask.element_lay()?,
            },
            Row::Read | Row::TakeCell => Kind::Load {
                ptr: 1,
                place: ask.place()?,
            },
            Row::Write => Kind::Store {
                ptr: 1,
                value: 3,
                place: ask.place()?,
            },
            Row::AllocCell | Row::AllocArray => {
                let count = (row == Row::AllocArray).then_some(2);
                let option = ask.option(Ty::Ptr)?;
                let lay = ask.element_lay()?;
                let malloc = self.fixed(ask, Fixed::Malloc)?;
                let test = self.test(ask)?;
                let checked = match count {
                    Some(_) => Some(self.checked(ask)?),
                    None => None,
                };
                Kind::Alloc(Alloc {
                    lay,
                    count,
                    malloc,
                    test,
                    checked,
                    option,
                })
            }
            Row::FreeCell | Row::FreeArray => Kind::Free {
                ptr: 2,
                free: self.fixed(ask, Fixed::Free)?,
            },
            Row::MoveArray => Kind::MoveArray {
                src: 2,
                dst: 3,
                count: 6,
                lay: ask.element_lay()?,
                memmove: self.fixed(ask, Fixed::Memmove)?,
            },
            Row::Puts => Kind::Puts {
                text: 1,
                puts: self.fixed(ask, Fixed::Puts)?,
            },
            Row::Exit => Kind::Exit {
                status: 1,
                exit: self.fixed(ask, Fixed::Exit)?,
            },
        })
    }

    /// The plan of an extern that is not in the table: a C symbol named as
    /// the extern is declared, taking one C type for each argument that
    /// exists and giving back the C type of the result (`lang.md` 5).
    fn plan_symbol(&mut self, ask: &mut Ask<'_, '_>) -> Result<Kind, LowerError> {
        let (name, kind) = ask
            .cx
            .signature()
            .global(ask.call.extern_id)
            .map(|decl| (decl.name, decl.kind))
            .ok_or_else(|| ask.internal("a call names an extern the signature does not have"))?;
        if kind != GlobalKind::Extern {
            return Err(
                ask.internal("the table of externs was asked about a global that is no extern")
            );
        }
        let name = (ask.names)(name);
        let mut params = Vec::new();
        let mut ctypes = Vec::new();
        for (index, arg) in ask.call.args.iter().enumerate() {
            if !arg.presence.exists() {
                continue;
            }
            let ctype = ask
                .ctype(&arg.ty)?
                .ok_or_else(|| ask.internal("an argument that exists has a type of no size"))?;
            ctypes.push(ctype);
            params.push((index, ctype));
        }
        let result = ask.ctype(ask.call.result)?;
        let symbol = self.declare(ask, &name, ctypes, result)?;
        Ok(Kind::Symbol { symbol, params })
    }

    /// The symbol of one of the fixed C functions, declared the first time.
    fn fixed(&mut self, ask: &mut Ask<'_, '_>, which: Fixed) -> Result<SymbolId, LowerError> {
        let (name, params, result) = which.signature();
        self.declare(ask, name, params, result)
    }

    /// Declares a C symbol once for the program. A second declaration with
    /// other C types is refused: C has one prototype for a name.
    fn declare(
        &mut self,
        ask: &mut Ask<'_, '_>,
        name: &str,
        params: Vec<CType>,
        result: Option<CType>,
    ) -> Result<SymbolId, LowerError> {
        if let Some(id) = self.symbols.get(name).copied() {
            let same = ask
                .leaves
                .builder()
                .program()
                .symbol(id)
                .is_some_and(|symbol| symbol.params == params && symbol.result == result);
            if same {
                return Ok(id);
            }
            let first = ask
                .leaves
                .builder()
                .program()
                .symbol(id)
                .map(|symbol| (symbol.params.clone(), symbol.result))
                .unwrap_or_default();
            return Err(LowerError::SymbolHasTwoTypes {
                origin: ask.call.origin,
                declared: ask.call.extern_id,
                symbol: name.to_string(),
                first,
                second: (params, result),
            });
        }
        if !is_name(name) {
            return Err(ask.internal("an extern has a name that is no C symbol"));
        }
        let id = ask
            .leaves
            .builder_mut()
            .symbol(name, params, result)
            .map_err(|error| ask.built(&error))?;
        self.symbols.insert(name.to_string(), id);
        Ok(id)
    }

    /// The variant a checked operation gives back.
    fn checked(&mut self, ask: &mut Ask<'_, '_>) -> Result<VariantId, LowerError> {
        if let Some(id) = self.checked {
            return Ok(id);
        }
        let ctors = vec![
            CtorDef {
                name: "value".to_string(),
                fields: vec![Ty::I64],
            },
            CtorDef {
                name: "overflow".to_string(),
                fields: Vec::new(),
            },
        ];
        let id = declare_variant(ask, "u64_checked", ctors)?;
        self.checked = Some(id);
        Ok(id)
    }

    /// The variant the test of an address against null gives back.
    fn test(&mut self, ask: &mut Ask<'_, '_>) -> Result<VariantId, LowerError> {
        if let Some(id) = self.test {
            return Ok(id);
        }
        let ctors = vec![
            CtorDef {
                name: "equal".to_string(),
                fields: Vec::new(),
            },
            CtorDef {
                name: "differ".to_string(),
                fields: Vec::new(),
            },
        ];
        let id = declare_variant(ask, "ptr_test", ctors)?;
        self.test = Some(id);
        Ok(id)
    }
}

/// Declares a variant of the table's own under a name that no variant or
/// struct of the program has, appending `_N` while it is taken.
fn declare_variant(
    ask: &mut Ask<'_, '_>,
    base: &str,
    ctors: Vec<CtorDef>,
) -> Result<VariantId, LowerError> {
    let builder = ask.leaves.builder_mut();
    let number = builder.program().variants.len();
    let mut name = base.to_string();
    while type_name_taken(builder, &name) {
        name = format!("{name}_{number}");
    }
    builder
        .variant(&name, ctors)
        .map_err(|error| ask.built(&error))
}

/// True when a variant or a struct of the program has this name: the two
/// share one namespace in the text form.
fn type_name_taken(builder: &Builder, name: &str) -> bool {
    let program = builder.program();
    program.variants.iter().any(|variant| variant.name == name)
        || program.layouts.iter().any(|layout| layout.name == name)
}

/// What planning one call reads.
struct Ask<'a, 'c> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
    leaves: &'a mut Leaves,
    call: &'a ExternCall<'c>,
}

impl Ask<'_, '_> {
    /// An error that only a defect of the compiler can give.
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.call.origin,
            what,
        }
    }

    /// The error of the builder refusing what the table asked of it.
    fn built(&self, _error: &BuildError) -> LowerError {
        self.internal("the runtime IR refused what the table of externs declared")
    }

    /// The error of the table of leaves about a type: LUS6002 when the type
    /// has no layout, and a defect of the compiler otherwise.
    fn leaf_error(&mut self, error: LeafError, ty: &Value) -> LowerError {
        match error {
            LeafError::NoLayout(why) => {
                let forced = force(self.cx, ty.clone()).unwrap_or_else(|_| ty.clone());
                match quote(self.cx, self.call.depth, &forced, QuoteMode::Folded) {
                    Ok(term) => LowerError::NoLayout {
                        origin: self.call.origin,
                        ty: term,
                        why,
                    },
                    Err(_) => self.internal("a type with no layout could not be printed"),
                }
            }
            LeafError::Core(_) => self.internal("the core refused a type an extern names"),
            LeafError::Build(_) => self.internal("the runtime IR refused the layout of a type"),
            LeafError::Internal(what) => self.internal(what),
            // A type deeper than the walk goes is a limit of the compiler
            // (`lang.md` section 8, LUS9002), not a defect of it.
            LeafError::TooDeep => LowerError::TooDeep {
                origin: self.call.origin,
            },
        }
    }

    fn leaves_of(&mut self, ty: &Value) -> Result<Vec<Ty>, LowerError> {
        let found = self
            .leaves
            .leaves_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    fn lay_of(&mut self, ty: &Value) -> Result<Lay, LowerError> {
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// The `T` of the call: its first argument, given as a value.
    fn element(&self) -> Result<Value, LowerError> {
        self.call
            .args
            .first()
            .and_then(|arg| arg.value.clone())
            .ok_or_else(|| self.internal("the type argument of an extern is not given"))
    }

    /// What a place of `T` holds in memory, or `None` when `T` has no size and
    /// a place of it takes no byte.
    fn element_lay(&mut self) -> Result<Option<Lay>, LowerError> {
        let element = self.element()?;
        if self.leaves_of(&element)?.is_empty() {
            return Ok(None);
        }
        self.lay_of(&element).map(Some)
    }

    /// Where each leaf of a `T` sits in a place of `T`.
    fn place(&mut self) -> Result<Place, LowerError> {
        match self.element_lay()? {
            None => Ok(Place::Nothing),
            Some(Lay::Leaf(ty)) => Ok(Place::Leaf(ty)),
            Some(Lay::Struct(id)) => self.struct_place(id, 0),
            Some(Lay::Array { .. }) => Err(self.internal("a cell of array type has no place")),
        }
    }

    /// The fields of a struct of the program, nested structs nested.
    fn struct_place(&self, id: LayoutId, depth: usize) -> Result<Place, LowerError> {
        if depth >= MAX_STRUCT_DEPTH {
            return Err(self.internal("a record is nested too deep to load or store"));
        }
        let fields = self
            .leaves
            .builder()
            .program()
            .layout(id)
            .map(|def| def.fields.clone())
            .ok_or_else(|| self.internal("a struct the program does not have"))?;
        let mut places = Vec::with_capacity(fields.len());
        for field in fields {
            places.push(match field {
                Lay::Leaf(ty) => Place::Leaf(ty),
                Lay::Struct(inner) => self.struct_place(inner, depth.saturating_add(1))?,
                Lay::Array { .. } => {
                    return Err(self.internal("a field of array type has no place"));
                }
            });
        }
        Ok(Place::Struct(id, places))
    }

    /// The decision variant of the call's result: a `Dec` is one leaf.
    fn decision(&mut self) -> Result<VariantId, LowerError> {
        let result = self.call.result.clone();
        match self.leaves_of(&result)?.as_slice() {
            [Ty::Variant(id)] => Ok(*id),
            _ => Err(self.internal("the result of a comparison is not one variant")),
        }
    }

    /// The `Option` of the call's result, whose `some` holds one leaf of type
    /// `held`, with the numbers of its two constructors.
    fn option(&mut self, held: Ty) -> Result<OptionOf, LowerError> {
        let result = self.call.result.clone();
        let [Ty::Variant(id)] = self.leaves_of(&result)?[..] else {
            return Err(self.internal("the result of an extern is not the Option it declares"));
        };
        let program = self.leaves.builder().program();
        let def = program
            .variant(id)
            .ok_or_else(|| self.internal("a variant the program does not have"))?;
        let find = |fields: &[Ty]| {
            def.ctors
                .iter()
                .position(|ctor| ctor.fields == fields)
                .and_then(|place| u32::try_from(place).ok())
        };
        match (def.ctors.len(), find(&[held]), find(&[])) {
            (2, Some(some), Some(none)) => Ok(OptionOf {
                variant: id,
                some,
                none,
            }),
            _ => Err(self.internal("the result of an extern is not the Option it declares")),
        }
    }

    /// The C type of a value of a type, or `None` when it has no size.
    fn ctype(&mut self, ty: &Value) -> Result<Option<CType>, LowerError> {
        if self.leaves_of(ty)?.is_empty() {
            return Ok(None);
        }
        Ok(Some(match self.lay_of(ty)? {
            Lay::Leaf(leaf) => CType::Leaf(leaf),
            Lay::Struct(id) => CType::Struct(id),
            Lay::Array { .. } => {
                return Err(self.internal("C passes no array by value"));
            }
        }))
    }
}

/// The `Option` a call gives back, with its two constructors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OptionOf {
    variant: VariantId,
    some: u32,
    none: u32,
}

/// Where the leaves of a value sit in a place in memory.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Place {
    /// The type has no size: the place holds no byte.
    Nothing,
    /// One leaf, at the address itself.
    Leaf(Ty),
    /// A struct: each field in order, at its `FieldAddr`.
    Struct(LayoutId, Vec<Place>),
}

impl Place {
    /// How many leaves the place holds.
    fn count(&self) -> usize {
        match self {
            Place::Nothing => 0,
            Place::Leaf(_) => 1,
            Place::Struct(_, fields) => fields.iter().map(Place::count).sum(),
        }
    }
}

/// The plan of `alloc_cell` and `alloc_array`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Alloc {
    /// What one cell holds, or `None` when it has no size.
    lay: Option<Lay>,
    /// The argument that counts the cells of an array.
    count: Option<usize>,
    malloc: SymbolId,
    /// The variant of the test of the address against null.
    test: VariantId,
    /// The variant of the checked product, for an array.
    checked: Option<VariantId>,
    option: OptionOf,
}

/// What a call of an extern lowers to, decided with every id it needs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Plan {
    kind: Kind,
    origin: Origin,
    /// How many arguments the call has, binders of every mark counted.
    args: usize,
}

/// The shapes of the plans. A field that names an argument holds its number
/// among the binders of the extern.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Kind {
    Less {
        a: usize,
        b: usize,
        dec: VariantId,
    },
    Equal {
        a: usize,
        b: usize,
        dec: VariantId,
    },
    Add {
        a: usize,
        b: usize,
    },
    Succ {
        x: usize,
    },
    Sub {
        a: usize,
        b: usize,
    },
    Half {
        x: usize,
    },
    AddChecked {
        a: usize,
        b: usize,
        checked: VariantId,
        option: OptionOf,
    },
    Null,
    Same {
        from: usize,
    },
    At {
        base: usize,
        index: usize,
        of: Option<Lay>,
    },
    Load {
        ptr: usize,
        place: Place,
    },
    Store {
        ptr: usize,
        value: usize,
        place: Place,
    },
    Alloc(Alloc),
    Free {
        ptr: usize,
        free: SymbolId,
    },
    MoveArray {
        src: usize,
        dst: usize,
        count: usize,
        lay: Option<Lay>,
        memmove: SymbolId,
    },
    Puts {
        text: usize,
        puts: SymbolId,
    },
    Exit {
        status: usize,
        exit: SymbolId,
    },
    Symbol {
        symbol: SymbolId,
        /// Each argument that crosses, with its C type.
        params: Vec<(usize, CType)>,
    },
}

impl Plan {
    /// Writes the call into the function, at the end of the open block `at`,
    /// with one list of leaves for each argument (empty for one that is
    /// `Erased` or `Empty`). An allocation adds blocks and leaves the block
    /// where they meet open.
    pub fn emit(
        &self,
        function: &mut FunctionBuilder<'_>,
        at: BlockId,
        args: &[Vec<ValueId>],
    ) -> Result<Lowered, LowerError> {
        if args.len() != self.args {
            return Err(self.internal("a call of an extern with the wrong number of arguments"));
        }
        let mut out = Emit {
            function,
            args,
            origin: self.origin,
        };
        let value = |leaves: Vec<ValueId>| Lowered {
            leaves,
            block: at,
            ended: false,
        };
        Ok(match &self.kind {
            Kind::Less { a, b, dec } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Less { a, b, dec: *dec })?)
            }
            Kind::Equal { a, b, dec } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Equal { a, b, dec: *dec })?)
            }
            Kind::Add { a, b } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Add {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Succ { x } => {
                let a = out.one(*x)?;
                let b = out.value(Op::ConstI64(1))?;
                value(out.op(Op::Add {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Sub { a, b } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Sub {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Half { x } => {
                let a = out.one(*x)?;
                value(out.op(Op::ShiftRight { a, by: 1 })?)
            }
            Kind::AddChecked {
                a,
                b,
                checked,
                option,
            } => out.add_checked(at, *a, *b, *checked, *option)?,
            Kind::Null => value(out.op(Op::ConstNull)?),
            Kind::Same { from } => value(vec![out.one(*from)?]),
            Kind::At { base, index, of } => {
                let (base, index) = (out.one(*base)?, out.one(*index)?);
                match of {
                    // A place of no size takes no byte, so every element of
                    // the array is at its base.
                    None => value(vec![base]),
                    Some(of) => value(out.op(Op::ElemAddr {
                        base,
                        of: of.clone(),
                        index,
                        in_bounds: false,
                    })?),
                }
            }
            Kind::Load { ptr, place } => {
                let ptr = out.one(*ptr)?;
                let mut got = Vec::with_capacity(place.count());
                out.load(ptr, place, &mut got)?;
                value(got)
            }
            Kind::Store {
                ptr,
                value: stored,
                place,
            } => {
                let ptr = out.one(*ptr)?;
                let leaves = out.arg(*stored)?.to_vec();
                if leaves.len() != place.count() {
                    return Err(out.internal("the value written has other leaves than its type"));
                }
                let mut rest = leaves.as_slice();
                out.store(ptr, place, &mut rest)?;
                value(Vec::new())
            }
            Kind::Alloc(alloc) => out.alloc(at, alloc)?,
            Kind::Free { ptr, free } => {
                let ptr = out.one(*ptr)?;
                out.op(Op::CallSymbol {
                    symbol: *free,
                    args: vec![CArg::Leaf(ptr)],
                })?;
                value(Vec::new())
            }
            Kind::MoveArray {
                src,
                dst,
                count,
                lay,
                memmove,
            } => {
                let (src, dst, count) = (out.one(*src)?, out.one(*dst)?, out.one(*count)?);
                // Cells of no size take no byte, and there is nothing to move.
                if let Some(lay) = lay {
                    let size = out.value(Op::SizeOf(lay.clone()))?;
                    let bytes = out.value(Op::Mul {
                        a: size,
                        b: count,
                        no_wrap: false,
                    })?;
                    out.op(Op::CallSymbol {
                        symbol: *memmove,
                        args: vec![CArg::Leaf(dst), CArg::Leaf(src), CArg::Leaf(bytes)],
                    })?;
                }
                value(Vec::new())
            }
            Kind::Puts { text, puts } => {
                let text = out.one(*text)?;
                out.op(Op::CallSymbol {
                    symbol: *puts,
                    args: vec![CArg::Leaf(text)],
                })?;
                value(Vec::new())
            }
            Kind::Exit { status, exit } => {
                let status = out.one(*status)?;
                out.op(Op::CallSymbol {
                    symbol: *exit,
                    args: vec![CArg::Leaf(status)],
                })?;
                out.end(End::Unreachable)?;
                Lowered {
                    leaves: Vec::new(),
                    block: at,
                    ended: true,
                }
            }
            Kind::Symbol { symbol, params } => {
                let mut crossing = Vec::with_capacity(params.len());
                for (index, ctype) in params {
                    let leaves = out.arg(*index)?;
                    crossing.push(match ctype {
                        CType::Struct(id) => CArg::Struct(*id, leaves.to_vec()),
                        CType::Leaf(_) | CType::Int => match leaves {
                            [one] => CArg::Leaf(*one),
                            _ => {
                                return Err(out.internal(
                                    "an argument of a C symbol has other leaves than its C type",
                                ));
                            }
                        },
                    });
                }
                value(out.op(Op::CallSymbol {
                    symbol: *symbol,
                    args: crossing,
                })?)
            }
        })
    }

    /// An error that only a defect of the compiler can give.
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.origin,
            what,
        }
    }
}

/// What writing one call works on.
struct Emit<'f, 'b, 'a> {
    function: &'f mut FunctionBuilder<'b>,
    args: &'a [Vec<ValueId>],
    origin: Origin,
}

impl Emit<'_, '_, '_> {
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.origin,
            what,
        }
    }

    fn built(&self, _error: BuildError) -> LowerError {
        self.internal("the runtime IR refused an instruction of an extern")
    }

    fn arg(&self, index: usize) -> Result<&[ValueId], LowerError> {
        self.args
            .get(index)
            .map(Vec::as_slice)
            .ok_or_else(|| self.internal("an argument of an extern is missing"))
    }

    /// The one leaf of an argument.
    fn one(&self, index: usize) -> Result<ValueId, LowerError> {
        match self.arg(index)? {
            [leaf] => Ok(*leaf),
            _ => Err(self.internal("an argument of an extern is not one leaf")),
        }
    }

    fn op(&mut self, op: Op) -> Result<Vec<ValueId>, LowerError> {
        self.function.op(op).map_err(|error| self.built(error))
    }

    /// The one value an instruction defines.
    fn value(&mut self, op: Op) -> Result<ValueId, LowerError> {
        match self.op(op)?.as_slice() {
            [one] => Ok(*one),
            _ => Err(self.internal("an instruction gave other than one value")),
        }
    }

    fn block(&mut self, params: &[Ty]) -> Result<(BlockId, Vec<ValueId>), LowerError> {
        self.function
            .block(params)
            .map_err(|error| self.built(error))
    }

    fn at(&mut self, block: BlockId) -> Result<(), LowerError> {
        self.function.at(block).map_err(|error| self.built(error))
    }

    fn end(&mut self, end: End) -> Result<(), LowerError> {
        self.function.end(end).map_err(|error| self.built(error))
    }

    /// Loads each leaf of a place, in order.
    fn load(
        &mut self,
        address: ValueId,
        place: &Place,
        got: &mut Vec<ValueId>,
    ) -> Result<(), LowerError> {
        match place {
            Place::Nothing => Ok(()),
            Place::Leaf(ty) => {
                got.push(self.value(Op::Load {
                    from: address,
                    ty: *ty,
                    volatile: false,
                })?);
                Ok(())
            }
            Place::Struct(of, fields) => {
                for (number, field) in fields.iter().enumerate() {
                    let at = self.field(address, *of, number)?;
                    self.load(at, field, got)?;
                }
                Ok(())
            }
        }
    }

    /// Stores the leaves of a value into a place, in order.
    fn store(
        &mut self,
        address: ValueId,
        place: &Place,
        rest: &mut &[ValueId],
    ) -> Result<(), LowerError> {
        match place {
            Place::Nothing => Ok(()),
            Place::Leaf(_) => {
                let Some((first, others)) = rest.split_first() else {
                    return Err(self.internal("the value written is short of a leaf"));
                };
                *rest = others;
                self.op(Op::Store {
                    to: address,
                    value: *first,
                    volatile: false,
                })?;
                Ok(())
            }
            Place::Struct(of, fields) => {
                for (number, field) in fields.iter().enumerate() {
                    let at = self.field(address, *of, number)?;
                    self.store(at, field, rest)?;
                }
                Ok(())
            }
        }
    }

    /// The address of a field of a struct.
    fn field(&mut self, base: ValueId, of: LayoutId, number: usize) -> Result<ValueId, LowerError> {
        let field =
            u32::try_from(number).map_err(|_| self.internal("a struct has too many fields"))?;
        self.value(Op::FieldAddr { base, of, field })
    }

    /// `add_u64_checked`: the checked sum, then a switch that makes the
    /// program's `Option` of it, and a block where both meet.
    fn add_checked(
        &mut self,
        at: BlockId,
        a: usize,
        b: usize,
        checked: VariantId,
        option: OptionOf,
    ) -> Result<Lowered, LowerError> {
        let (a, b) = (self.one(a)?, self.one(b)?);
        let sum = self.value(Op::AddChecked {
            a,
            b,
            option: checked,
        })?;
        let (fits, held) = self.block(&[Ty::I64])?;
        let (over, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(option.variant)])?;
        self.at(at)?;
        self.end(End::Switch {
            on: sum,
            arms: vec![(0, fits), (1, over)],
        })?;
        self.at(fits)?;
        self.make(option.variant, option.some, held, join)?;
        self.at(over)?;
        self.make(option.variant, option.none, Vec::new(), join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// `alloc_cell` and `alloc_array`: the size in bytes, checked against
    /// overflow for an array, then `malloc`, then the test of its address
    /// against null. Null and an overflow are `none`; any other address is
    /// `some`.
    fn alloc(&mut self, at: BlockId, plan: &Alloc) -> Result<Lowered, LowerError> {
        let Alloc {
            lay,
            count,
            malloc,
            test,
            checked,
            option,
        } = plan.clone();
        let size = match lay {
            Some(lay) => self.value(Op::SizeOf(lay))?,
            None => self.value(Op::ConstI64(0))?,
        };
        let product = match (count, checked) {
            (Some(count), Some(checked)) => {
                let count = self.one(count)?;
                Some(self.value(Op::MulChecked {
                    a: size,
                    b: count,
                    option: checked,
                })?)
            }
            (None, _) => None,
            (Some(_), None) => {
                return Err(self.internal("an array allocation with no checked product"));
            }
        };
        // The block that calls `malloc`: the block of the call for a cell,
        // and the arm where the product fits for an array.
        let (call, bytes) = match product {
            Some(_) => {
                let (block, params) = self.block(&[Ty::I64])?;
                let bytes = match params.as_slice() {
                    [bytes] => *bytes,
                    _ => {
                        return Err(self.internal("a block has other parameters than it was given"));
                    }
                };
                (block, bytes)
            }
            None => (at, size),
        };
        let (none, _) = self.block(&[])?;
        let (some, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(option.variant)])?;
        if let Some(product) = product {
            self.at(at)?;
            self.end(End::Switch {
                on: product,
                arms: vec![(0, call), (1, none)],
            })?;
        }
        self.at(call)?;
        let address = self.value(Op::CallSymbol {
            symbol: malloc,
            args: vec![CArg::Leaf(bytes)],
        })?;
        let null = self.value(Op::ConstNull)?;
        let equal = self.value(Op::Equal {
            a: address,
            b: null,
            dec: test,
        })?;
        self.end(End::Switch {
            on: equal,
            arms: vec![(0, none), (1, some)],
        })?;
        self.at(none)?;
        self.make(option.variant, option.none, Vec::new(), join)?;
        self.at(some)?;
        self.make(option.variant, option.some, vec![address], join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// Makes a constructor of a variant in the open block and jumps with it
    /// to `join`.
    fn make(
        &mut self,
        variant: VariantId,
        ctor: u32,
        fields: Vec<ValueId>,
        join: BlockId,
    ) -> Result<(), LowerError> {
        let made = self.value(Op::Make {
            variant,
            ctor,
            fields,
        })?;
        self.end(End::Jump {
            to: join,
            args: vec![made],
        })
    }
}
