//! A builder for the runtime IR: it makes a `Program` from Rust code without
//! anyone counting values by hand.
//!
//! It refuses what the text form cannot say, so everything it builds prints
//! and reads back as itself: a name is a name of the grammar and is free in
//! its namespace, a variant has two constructors or more, and every id an
//! instruction holds is one the program has.

use super::parse::MOST_ARRAY_DEPTH;
use super::{
    Block, BlockId, CArg, CType, CtorDef, DataDef, DataId, Datum, Declared, DeclaredId, End,
    Export, FuncId, Function, FunctionFacts, Inst, Lay, LayoutId, Op, ParamFacts, Program,
    StringId, StructDef, Symbol, SymbolId, Ty, ValueId, VariantDef, VariantId, VectorTy,
};

/// What the builder refuses, and why.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BuildError {
    /// A name that the text form cannot write.
    BadName {
        /// What was being named.
        what: &'static str,
        /// The name.
        name: String,
    },
    /// A name that something else has already.
    NameTaken {
        /// What was being named.
        what: &'static str,
        /// The name.
        name: String,
    },
    /// A variant with fewer than two constructors.
    TooFewCtors {
        /// What the variant is called.
        name: String,
    },
    /// A variant whose tag is given bytes that are not 1, 2, 4 or 8.
    BadTagWidth {
        /// What the variant is called.
        name: String,
        /// The bytes it was given.
        width: u32,
    },
    /// An id no definition has.
    Unknown {
        /// What the id names.
        what: &'static str,
        /// Its number.
        number: u32,
    },
    /// An instruction added after the end of its block.
    AfterEnd {
        /// The block.
        block: u32,
    },
    /// A second end for one block.
    SecondEnd {
        /// The block.
        block: u32,
    },
    /// A block that was left without an end.
    NoEnd {
        /// The block.
        block: u32,
    },
    /// A function with no block at all.
    NoBlocks {
        /// What the function is called.
        name: String,
    },
    /// An instruction or an end with no block open.
    NoBlockOpen,
    /// An instruction whose results cannot be counted, because a struct it
    /// names holds itself by value.
    NoResults,
    /// A function whose body was built a second time.
    Twice {
        /// What the function is called.
        name: String,
    },
    /// An array nested inside arrays deeper than the text form writes one,
    /// [`MOST_ARRAY_DEPTH`].
    ArrayTooDeep,
    /// A constructor whose places in memory do not hold its fields, in
    /// order.
    CtorMemory {
        /// What the constructor is called.
        name: String,
    },
    /// Facts that do not have one entry for each parameter.
    WrongFacts {
        /// How many parameters the function has.
        want: usize,
        /// How many entries the facts have.
        got: usize,
    },
}

impl std::fmt::Display for BuildError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BuildError::BadName { what, name } => {
                write!(
                    out,
                    "`{name}` is not a name the text form can write, so it cannot name a {what}"
                )
            }
            BuildError::NameTaken { what, name } => {
                write!(
                    out,
                    "the name `{name}` is taken already, so it cannot name a {what}"
                )
            }
            BuildError::TooFewCtors { name } => {
                write!(out, "the variant `{name}` has fewer than two constructors")
            }
            BuildError::BadTagWidth { name, width } => {
                write!(
                    out,
                    "the tag of the variant `{name}` cannot be {width} bytes: it is 1, 2, 4 or 8"
                )
            }
            BuildError::Unknown { what, number } => {
                write!(out, "no {what} has the id {number}")
            }
            BuildError::AfterEnd { block } => {
                write!(out, "the block b{block} has ended already")
            }
            BuildError::SecondEnd { block } => write!(out, "the block b{block} ends twice"),
            BuildError::NoEnd { block } => write!(out, "the block b{block} has no end"),
            BuildError::NoBlocks { name } => {
                write!(out, "the function `{name}` has no block")
            }
            BuildError::NoBlockOpen => write!(out, "no block is open"),
            BuildError::NoResults => write!(
                out,
                "the values this instruction gives cannot be counted: a struct holds itself"
            ),
            BuildError::Twice { name } => {
                write!(out, "the body of the function `{name}` is built twice")
            }
            BuildError::ArrayTooDeep => {
                write!(out, "an array nests at most {MOST_ARRAY_DEPTH} deep")
            }
            BuildError::CtorMemory { name } => write!(
                out,
                "what the constructor `{name}` holds in memory is not its fields"
            ),
            BuildError::WrongFacts { want, got } => {
                write!(
                    out,
                    "the function takes {want} parameters and the facts have {got} entries"
                )
            }
        }
    }
}

/// Says that an array nests no deeper than the reader of the text form takes,
/// so that what is built prints and reads back, and every walk over a layout
/// stays short.
fn check_depth(lay: &Lay) -> Result<(), BuildError> {
    if lay.array_depth() > MOST_ARRAY_DEPTH {
        return Err(BuildError::ArrayTooDeep);
    }
    Ok(())
}

/// True for a word the text form reads as a type wherever it stands: a leaf,
/// a word that marks one, or a vector, written as an integer type, `x` and
/// digits, whatever the digits are.
pub fn is_type_word(word: &str) -> bool {
    matches!(
        word,
        "i64"
            | "i32"
            | "i16"
            | "i8"
            | "f32"
            | "f64"
            | "byte"
            | "ptr"
            | "code"
            | "int"
            | "const"
            | "signed"
            | "unaligned"
    ) || VectorTy::of_text(word).is_some()
}

/// True when the text form can write this name: a letter or `_`, then letters,
/// digits and `_`, and not one of the words that name a type.
pub fn is_name(name: &str) -> bool {
    if is_type_word(name) {
        return false;
    }
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() && first != b'_' {
        return false;
    }
    bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// Makes a program. Declarations come first, then the body of each function.
#[derive(Default)]
pub struct Builder {
    program: Program,
    /// The names of the variants and of the struct layouts, which share one
    /// namespace: a name in a layout means one or the other.
    types: Vec<String>,
    symbols: Vec<String>,
    functions: Vec<String>,
    /// Which functions have a body already.
    built: Vec<bool>,
}

impl Builder {
    /// A builder for an empty program.
    pub fn new() -> Self {
        Builder::default()
    }

    /// Declares a variant type and gives back its id.
    pub fn variant(&mut self, name: &str, ctors: Vec<CtorDef>) -> Result<VariantId, BuildError> {
        self.declare_variant(name, ctors, false, None)
    }

    /// Declares a variant whose tag has the bytes `width`, 1, 2, 4 or 8,
    /// as `#[tagged(W)]` fixes them ([`VariantDef::tagged`]), and gives back
    /// its id.
    pub fn tagged_variant(
        &mut self,
        name: &str,
        ctors: Vec<CtorDef>,
        width: u32,
    ) -> Result<VariantId, BuildError> {
        if !matches!(width, 1 | 2 | 4 | 8) {
            return Err(BuildError::BadTagWidth {
                name: name.to_string(),
                width,
            });
        }
        self.declare_variant(name, ctors, false, Some(width))
    }

    /// Declares a variant with no tag, a layout of memory alone
    /// ([`VariantDef::untagged`]), and gives back its id.
    pub fn untagged_variant(
        &mut self,
        name: &str,
        ctors: Vec<CtorDef>,
    ) -> Result<VariantId, BuildError> {
        self.declare_variant(name, ctors, true, None)
    }

    fn declare_variant(
        &mut self,
        name: &str,
        ctors: Vec<CtorDef>,
        untagged: bool,
        tagged: Option<u32>,
    ) -> Result<VariantId, BuildError> {
        self.claim_type(name, "variant")?;
        if ctors.len() < 2 {
            return Err(BuildError::TooFewCtors {
                name: name.to_string(),
            });
        }
        let mut seen: Vec<&str> = Vec::with_capacity(ctors.len());
        for ctor in &ctors {
            if !is_name(&ctor.name) {
                return Err(BuildError::BadName {
                    what: "constructor",
                    name: ctor.name.clone(),
                });
            }
            if seen.contains(&ctor.name.as_str()) {
                return Err(BuildError::NameTaken {
                    what: "constructor",
                    name: ctor.name.clone(),
                });
            }
            seen.push(&ctor.name);
            for field in &ctor.fields {
                self.check_ty(*field)?;
            }
            for lay in ctor.memory.iter().flatten() {
                self.check_lay(lay)?;
            }
        }
        // A constructor each of whose fields is its one leaf holds no place
        // in memory of its own, so that one variant has one form. A bounded
        // integer keeps its place, which holds the bound.
        let counts = match ctors.iter().any(|ctor| ctor.memory.is_some()) {
            true => self.program.leaf_counts(),
            false => Vec::new(),
        };
        let mut ctors = ctors;
        for ctor in &mut ctors {
            if !self.program.ctor_memory_fits(&counts, ctor) {
                return Err(BuildError::CtorMemory {
                    name: ctor.name.clone(),
                });
            }
            let leaves_only = ctor
                .memory
                .as_ref()
                .is_some_and(|lays| lays.iter().all(|lay| matches!(lay, Lay::Leaf(_))));
            if leaves_only {
                ctor.memory = None;
            }
        }
        let id = VariantId::new(as_index(self.program.variants.len()));
        self.types.push(name.to_string());
        self.program.variants.push(VariantDef {
            name: name.to_string(),
            ctors,
            untagged,
            tagged,
        });
        Ok(id)
    }

    /// Declares a struct layout and gives back its id.
    pub fn struct_layout(&mut self, name: &str, fields: &[Lay]) -> Result<LayoutId, BuildError> {
        self.claim_type(name, "layout")?;
        for field in fields {
            self.check_lay(field)?;
        }
        let id = LayoutId::new(as_index(self.program.layouts.len()));
        self.types.push(name.to_string());
        self.program.layouts.push(StructDef {
            name: name.to_string(),
            fields: fields.to_vec(),
        });
        Ok(id)
    }

    /// Declares a C function and gives back its id.
    pub fn symbol(
        &mut self,
        name: &str,
        params: Vec<CType>,
        result: Option<CType>,
    ) -> Result<SymbolId, BuildError> {
        self.symbol_with(name, params, false, result)
    }

    /// The same, for a C function written with `...` after its parameters
    /// when `variadic` is true (`lang.md` 5). The verifier says which C types
    /// such a function and a call of it may take.
    pub fn symbol_with(
        &mut self,
        name: &str,
        params: Vec<CType>,
        variadic: bool,
        result: Option<CType>,
    ) -> Result<SymbolId, BuildError> {
        if !is_name(name) {
            return Err(BuildError::BadName {
                what: "symbol",
                name: name.to_string(),
            });
        }
        if self.symbols.iter().any(|taken| taken == name) {
            return Err(BuildError::NameTaken {
                what: "symbol",
                name: name.to_string(),
            });
        }
        for ctype in params.iter().chain(result.iter()) {
            self.check_ctype(*ctype)?;
        }
        let id = SymbolId::new(as_index(self.program.symbols.len()));
        self.symbols.push(name.to_string());
        self.program.symbols.push(Symbol {
            name: name.to_string(),
            params,
            variadic,
            result,
        });
        Ok(id)
    }

    /// Adds a declared value and gives back its id. One name is one data
    /// symbol: a second mention of it gives the id of the first.
    pub fn declared(&mut self, name: &str, lay: Lay) -> DeclaredId {
        if let Some(at) = self
            .program
            .declared
            .iter()
            .position(|found| found.name == name)
        {
            return DeclaredId::new(as_index(at));
        }
        let id = DeclaredId::new(as_index(self.program.declared.len()));
        self.program.declared.push(Declared {
            name: name.to_string(),
            lay,
        });
        id
    }

    /// Adds a string constant and gives back its id.
    pub fn string(&mut self, bytes: &[u8]) -> StringId {
        let id = StringId::new(as_index(self.program.strings.len()));
        self.program.strings.push(bytes.to_vec());
        id
    }

    /// Adds a constant in read-only static data and gives back its id. A
    /// constant of the same layout and the same values is there once, and
    /// its id comes back: a value goes into static data once (`lang.md`
    /// 2.15).
    pub fn data(&mut self, lay: Lay, leaves: Vec<Datum>) -> Result<DataId, BuildError> {
        self.check_data(&lay, &leaves)?;
        let def = DataDef {
            lay,
            leaves,
            cell: false,
        };
        if let Some(found) = self.program.data.iter().position(|held| *held == def) {
            return Ok(DataId::new(as_index(found)));
        }
        let id = DataId::new(as_index(self.program.data.len()));
        self.program.data.push(def);
        Ok(id)
    }

    /// Adds a cell of static memory that holds these values when the
    /// program starts, and gives back its id. Each call makes a cell of its
    /// own: two cells that start alike are two addresses (`lang.md` 2.2).
    pub fn cell(&mut self, lay: Lay, leaves: Vec<Datum>) -> Result<DataId, BuildError> {
        self.check_data(&lay, &leaves)?;
        let id = DataId::new(as_index(self.program.data.len()));
        self.program.data.push(DataDef {
            lay,
            leaves,
            cell: true,
        });
        Ok(id)
    }

    /// Checks that a place of static data names only what the program has.
    fn check_data(&self, lay: &Lay, leaves: &[Datum]) -> Result<(), BuildError> {
        self.check_lay(lay)?;
        // The values nest only as deep as the variants do, which the
        // verifier bounds; the walk keeps its own stack all the same.
        let mut todo: Vec<&Datum> = leaves.iter().collect();
        while let Some(datum) = todo.pop() {
            match datum {
                Datum::I64(_) | Datum::Int { .. } | Datum::Vector { .. } | Datum::Null => {}
                Datum::String(id) => {
                    if self.program.string(*id).is_none() {
                        return Err(unknown("string", id.index()));
                    }
                }
                Datum::Data(id) => {
                    if self.program.data(*id).is_none() {
                        return Err(unknown("constant", id.index()));
                    }
                }
                Datum::Code(id) => self.check_func(*id)?,
                Datum::Declared(id) => {
                    if self.program.declared(*id).is_none() {
                        return Err(unknown("declared value", id.index()));
                    }
                }
                Datum::Field { base, of, .. } => {
                    if self.program.layout(*of).is_none() {
                        return Err(unknown("layout", of.index()));
                    }
                    todo.push(base);
                }
                Datum::Elem { base, of, .. } => {
                    self.check_lay(of)?;
                    todo.push(base);
                }
                Datum::Make {
                    variant,
                    ctor,
                    fields,
                } => {
                    let Some(def) = self.program.variant(*variant) else {
                        return Err(unknown("variant", variant.index()));
                    };
                    if def.ctor(*ctor).is_none() {
                        return Err(unknown("constructor", *ctor));
                    }
                    todo.extend(fields.iter());
                }
            }
        }
        Ok(())
    }

    /// Declares a function with no body. Every function is declared before any
    /// body is built, so that a call may go to a function built later.
    pub fn declare_function(&mut self, name: &str, results: Vec<Ty>) -> Result<FuncId, BuildError> {
        if !is_name(name) {
            return Err(BuildError::BadName {
                what: "function",
                name: name.to_string(),
            });
        }
        if self.functions.iter().any(|taken| taken == name) {
            return Err(BuildError::NameTaken {
                what: "function",
                name: name.to_string(),
            });
        }
        for ty in &results {
            self.check_ty(*ty)?;
        }
        let id = FuncId::new(as_index(self.program.functions.len()));
        self.functions.push(name.to_string());
        self.built.push(false);
        self.program.functions.push(Function {
            name: name.to_string(),
            results,
            blocks: Vec::new(),
            cycle: None,
            facts: FunctionFacts::default(),
        });
        Ok(id)
    }

    /// Opens the body of a function that was declared.
    pub fn function(&mut self, func: FuncId) -> Result<FunctionBuilder<'_>, BuildError> {
        let body = self.open(func)?;
        Ok(FunctionBuilder {
            builder: self,
            body,
        })
    }

    /// Opens the body of no function: blocks that are built and checked as
    /// those of a function are, and that [`FunctionBuilder::into_blocks`]
    /// hands back instead of keeping. A constant is folded from the
    /// instructions its value form lowers to.
    pub fn scratch(&mut self) -> FunctionBuilder<'_> {
        FunctionBuilder {
            builder: self,
            body: Body::scratch(),
        }
    }

    /// The body of a function that was declared, apart from the program:
    /// the program may grow while it is built, and [`Builder::define`]
    /// writes it into its function.
    pub fn open(&self, func: FuncId) -> Result<Body, BuildError> {
        let index = func.index() as usize;
        let Some(function) = self.program.function(func) else {
            return Err(BuildError::Unknown {
                what: "function",
                number: func.index(),
            });
        };
        if self.built.get(index).copied().unwrap_or(false) {
            return Err(BuildError::Twice {
                name: function.name.clone(),
            });
        }
        let mut body = Body::scratch();
        body.func = Some(func);
        Ok(body)
    }

    /// Writes the blocks of a body into its function. Nothing of the
    /// function changes until everything is in order.
    pub fn define(&mut self, mut body: Body) -> Result<(), BuildError> {
        body.close()?;
        // Blocks opened by `Body::scratch` belong to no function.
        let Some(func) = body.func else {
            return Err(BuildError::NoBlockOpen);
        };
        let index = func.index() as usize;
        if self.built.get(index).copied().unwrap_or(false) {
            return Err(BuildError::Twice {
                name: self
                    .program
                    .function(func)
                    .map(|function| function.name.clone())
                    .unwrap_or_default(),
            });
        }
        let Some(function) = self.program.functions.get_mut(index) else {
            return Err(BuildError::Unknown {
                what: "function",
                number: func.index(),
            });
        };
        if body.blocks.is_empty() {
            return Err(BuildError::NoBlocks {
                name: function.name.clone(),
            });
        }
        function.blocks = std::mem::take(&mut body.blocks);
        if let Some(facts) = body.facts.take() {
            function.facts = facts;
        }
        if let Some(cycle) = body.cycle {
            function.cycle = Some(cycle);
        }
        if let Some(slot) = self.built.get_mut(index) {
            *slot = true;
        }
        Ok(())
    }

    /// Makes a function one that C calls, under the name and with the C
    /// types of `export`. That the types are the function's is the
    /// verifier's to say.
    pub fn export(&mut self, export: Export) -> Result<(), BuildError> {
        if !is_name(&export.name) {
            return Err(BuildError::BadName {
                what: "export",
                name: export.name,
            });
        }
        if self
            .program
            .exports
            .iter()
            .any(|taken| taken.name == export.name)
        {
            return Err(BuildError::NameTaken {
                what: "export",
                name: export.name,
            });
        }
        self.check_func(export.func)?;
        for ctype in export.params.iter().chain(export.result.iter()) {
            self.check_ctype(*ctype)?;
        }
        self.program.exports.push(export);
        Ok(())
    }

    /// Says where the program starts.
    pub fn set_main(&mut self, func: FuncId) -> Result<(), BuildError> {
        self.check_func(func)?;
        self.program.main = Some(func);
        Ok(())
    }

    /// What has been built so far.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The program. A function that was declared and never given a block is an
    /// error, because the text form has no way to write one.
    pub fn finish(self) -> Result<Program, BuildError> {
        for function in &self.program.functions {
            if function.blocks.is_empty() {
                return Err(BuildError::NoBlocks {
                    name: function.name.clone(),
                });
            }
        }
        Ok(self.program)
    }

    /// Takes a name in the namespace that the variants and the layouts share.
    fn claim_type(&self, name: &str, what: &'static str) -> Result<(), BuildError> {
        if !is_name(name) {
            return Err(BuildError::BadName {
                what,
                name: name.to_string(),
            });
        }
        if self.types.iter().any(|taken| taken == name) {
            return Err(BuildError::NameTaken {
                what,
                name: name.to_string(),
            });
        }
        Ok(())
    }

    /// Says that a type names only what the program has.
    fn check_ty(&self, ty: Ty) -> Result<(), BuildError> {
        check_ty(&self.program, ty)
    }

    /// Says that a place in memory names only what the program has.
    fn check_lay(&self, lay: &Lay) -> Result<(), BuildError> {
        check_lay(&self.program, lay)
    }

    /// Says that a struct layout is one the program has.
    fn check_layout(&self, id: LayoutId) -> Result<(), BuildError> {
        check_layout(&self.program, id)
    }

    /// Says that a C type names only what the program has.
    fn check_ctype(&self, ctype: CType) -> Result<(), BuildError> {
        match ctype {
            CType::Int | CType::ConstPtr | CType::Signed(_) => Ok(()),
            CType::Leaf(ty) => self.check_ty(ty),
            CType::Struct(id) => self.check_layout(id),
        }
    }

    /// Says that a function is one the program has.
    fn check_func(&self, func: FuncId) -> Result<(), BuildError> {
        check_func(&self.program, func)
    }
}

/// Builds the blocks of one function in the program it belongs to. Values
/// are numbered as they are made.
pub struct FunctionBuilder<'a> {
    builder: &'a mut Builder,
    body: Body,
}

impl FunctionBuilder<'_> {
    /// Makes a block with one value for each parameter type, opens it, and
    /// gives back its id and its parameters. The first block is the entry, and
    /// its parameters are the function's.
    pub fn block(&mut self, params: &[Ty]) -> Result<(BlockId, Vec<ValueId>), BuildError> {
        self.body.block(&self.builder.program, params)
    }

    /// Opens a block that was made before, to add to it.
    pub fn at(&mut self, block: BlockId) -> Result<(), BuildError> {
        self.body.at(block)
    }

    /// Adds an instruction to the open block and gives back the values it
    /// defines.
    pub fn op(&mut self, op: Op) -> Result<Vec<ValueId>, BuildError> {
        self.body.op(&self.builder.program, op)
    }

    /// The instructions of the open block so far, in order, or `None` when
    /// no block is open.
    pub fn open_insts(&self) -> Option<&[Inst]> {
        self.body.open_insts()
    }

    /// Ends the open block and closes it.
    pub fn end(&mut self, end: End) -> Result<(), BuildError> {
        self.body.end(&self.builder.program, end)
    }

    /// Gives the function its facts. They are one entry for each parameter, or
    /// none at all when no parameter has one.
    pub fn set_facts(&mut self, facts: FunctionFacts) -> Result<(), BuildError> {
        self.body.set_facts(facts)
    }

    /// Puts the function in a recursion cycle.
    pub fn set_cycle(&mut self, cycle: u32) {
        self.body.set_cycle(cycle);
    }

    /// Writes the blocks into the function. Nothing of the function changes
    /// until everything is in order.
    pub fn finish(self) -> Result<(), BuildError> {
        self.builder.define(self.body)
    }

    /// The blocks as they were built, each with its end, and nothing of the
    /// program changed.
    pub fn into_blocks(self) -> Result<Vec<Block>, BuildError> {
        self.body.into_blocks()
    }
    /// The program so far and the body being built, apart: code that writes
    /// into a [`Body`] writes into this function.
    pub fn parts(&mut self) -> (&Program, &mut Body) {
        (&self.builder.program, &mut self.body)
    }
}

/// The blocks of one function, built apart from the program. Each call that
/// names something of the program is checked against the program it is
/// given, which only grows, so what was checked stays true.
#[derive(Debug)]
pub struct Body {
    /// The function the blocks are written into, or `None` for blocks that
    /// are handed back.
    func: Option<FuncId>,
    blocks: Vec<Block>,
    ends: Vec<Option<End>>,
    open: Option<usize>,
    next_value: u32,
    facts: Option<FunctionFacts>,
    cycle: Option<u32>,
}

impl Body {
    /// The body of no function: blocks that are built and checked as those
    /// of a function are, and that [`Body::into_blocks`] hands back.
    pub fn scratch() -> Body {
        Body {
            func: None,
            blocks: Vec::new(),
            ends: Vec::new(),
            open: None,
            next_value: 0,
            facts: None,
            cycle: None,
        }
    }

    /// Makes a block with one value for each parameter type, opens it, and
    /// gives back its id and its parameters. The first block is the entry, and
    /// its parameters are the function's.
    pub fn block(
        &mut self,
        program: &Program,
        params: &[Ty],
    ) -> Result<(BlockId, Vec<ValueId>), BuildError> {
        for ty in params {
            check_ty(program, *ty)?;
        }
        let id = BlockId::new(as_index(self.blocks.len()));
        let mut values = Vec::with_capacity(params.len());
        let mut pairs = Vec::with_capacity(params.len());
        for &ty in params {
            let value = self.value();
            values.push(value);
            pairs.push((value, ty));
        }
        self.open = Some(self.blocks.len());
        self.blocks.push(Block {
            params: pairs,
            insts: Vec::new(),
            end: End::Unreachable,
        });
        self.ends.push(None);
        Ok((id, values))
    }

    /// Opens a block that was made before, to add to it.
    pub fn at(&mut self, block: BlockId) -> Result<(), BuildError> {
        let index = block.index() as usize;
        if index >= self.blocks.len() {
            return Err(BuildError::Unknown {
                what: "block",
                number: block.index(),
            });
        }
        self.open = Some(index);
        Ok(())
    }

    /// Adds an instruction to the open block and gives back the values it
    /// defines.
    pub fn op(&mut self, program: &Program, op: Op) -> Result<Vec<ValueId>, BuildError> {
        check_op(program, &op)?;
        let Some(open) = self.open else {
            return Err(BuildError::NoBlockOpen);
        };
        if self.ends.get(open).is_some_and(Option::is_some) {
            return Err(BuildError::AfterEnd {
                block: as_index(open),
            });
        }
        let Some(count) = program.op_result_count(&op) else {
            // Every id of the op is there, so only a struct that holds itself
            // gets here, and this builder cannot make one.
            return Err(BuildError::NoResults);
        };
        let mut results = Vec::with_capacity(count);
        for _ in 0..count {
            results.push(self.value());
        }
        let Some(block) = self.blocks.get_mut(open) else {
            return Err(BuildError::NoBlockOpen);
        };
        block.insts.push(Inst {
            results: results.clone(),
            op,
        });
        Ok(results)
    }

    /// The instructions of the open block so far, in order, or `None` when
    /// no block is open.
    pub fn open_insts(&self) -> Option<&[Inst]> {
        self.blocks
            .get(self.open?)
            .map(|block| block.insts.as_slice())
    }

    /// Ends the open block and closes it.
    pub fn end(&mut self, program: &Program, end: End) -> Result<(), BuildError> {
        self.check_end(program, &end)?;
        let Some(open) = self.open else {
            return Err(BuildError::NoBlockOpen);
        };
        let Some(slot) = self.ends.get_mut(open) else {
            return Err(BuildError::NoBlockOpen);
        };
        if slot.is_some() {
            return Err(BuildError::SecondEnd {
                block: as_index(open),
            });
        }
        *slot = Some(end);
        self.open = None;
        Ok(())
    }

    /// Sends the jump or the tail call that ends a block to another block,
    /// with the same arguments. A block that ends otherwise is refused.
    pub fn redirect(&mut self, block: BlockId, to: BlockId) -> Result<(), BuildError> {
        self.check_block(to)?;
        let Some(Some(end)) = self.ends.get_mut(block.index() as usize) else {
            return Err(unknown("jump", block.index()));
        };
        match end {
            End::Jump { to: target, .. } => *target = to,
            End::TailCall { args, .. } => {
                let args = std::mem::take(args);
                *end = End::Jump { to, args };
            }
            _ => return Err(unknown("jump", block.index())),
        }
        Ok(())
    }

    /// The types of the parameters of a block.
    pub fn param_types(&self, block: BlockId) -> Result<Vec<Ty>, BuildError> {
        self.blocks
            .get(block.index() as usize)
            .map(|made| made.params.iter().map(|(_, ty)| *ty).collect())
            .ok_or_else(|| unknown("block", block.index()))
    }

    /// Gives the function its facts. They are one entry for each parameter, or
    /// none at all when no parameter has one.
    pub fn set_facts(&mut self, facts: FunctionFacts) -> Result<(), BuildError> {
        let want = self
            .blocks
            .first()
            .map(|block| block.params.len())
            .unwrap_or(0);
        let mut facts = facts;
        if facts
            .params
            .iter()
            .all(|param| *param == ParamFacts::default())
        {
            facts.params.clear();
        }
        if !facts.params.is_empty() && facts.params.len() != want {
            return Err(BuildError::WrongFacts {
                want,
                got: facts.params.len(),
            });
        }
        self.facts = Some(facts);
        Ok(())
    }

    /// Puts the function in a recursion cycle.
    pub fn set_cycle(&mut self, cycle: u32) {
        self.cycle = Some(cycle);
    }

    /// The blocks as they were built, each with its end, and nothing of the
    /// program changed.
    pub fn into_blocks(mut self) -> Result<Vec<Block>, BuildError> {
        self.close()?;
        Ok(std::mem::take(&mut self.blocks))
    }

    /// Gives each block its end, or names the block that has none.
    fn close(&mut self) -> Result<(), BuildError> {
        for (index, end) in self.ends.iter().enumerate() {
            let Some(end) = end.clone() else {
                return Err(BuildError::NoEnd {
                    block: as_index(index),
                });
            };
            let Some(block) = self.blocks.get_mut(index) else {
                return Err(BuildError::NoEnd {
                    block: as_index(index),
                });
            };
            block.end = end;
        }
        Ok(())
    }

    /// The next value of the function.
    fn value(&mut self) -> ValueId {
        let value = ValueId::new(self.next_value);
        self.next_value = self.next_value.saturating_add(1);
        value
    }

    /// Says that every id of an end is one the function or the program has.
    fn check_end(&self, program: &Program, end: &End) -> Result<(), BuildError> {
        match end {
            End::Unreachable | End::Return(_) => Ok(()),
            End::Jump { to, .. } => self.check_block(*to),
            End::Switch { arms, .. } => {
                for (_, block) in arms {
                    self.check_block(*block)?;
                }
                Ok(())
            }
            End::TailCall { func, .. } => check_func(program, *func),
        }
    }

    /// Says that a block is one this function has already made.
    fn check_block(&self, block: BlockId) -> Result<(), BuildError> {
        if (block.index() as usize) < self.blocks.len() {
            return Ok(());
        }
        Err(unknown("block", block.index()))
    }
}

/// Says that every id of an instruction is one the program has.
fn check_op(program: &Program, op: &Op) -> Result<(), BuildError> {
    match op {
        Op::ConstI64(_) | Op::ConstNull => Ok(()),
        Op::ConstString(id) => match program.string(*id) {
            Some(_) => Ok(()),
            None => Err(unknown("string", id.index())),
        },
        Op::ConstCode(id) => check_func(program, *id),
        Op::ConstDeclared(id) => match program.declared(*id) {
            Some(_) => Ok(()),
            None => Err(unknown("declared value", id.index())),
        },
        Op::ConstData(id) => match program.data(*id) {
            Some(_) => Ok(()),
            None => Err(unknown("constant", id.index())),
        },
        Op::SizeOf(lay) | Op::Slot(lay) | Op::Alloca { of: lay, .. } => check_lay(program, lay),
        Op::Const { .. }
        | Op::ConstVector { .. }
        | Op::Int { .. }
        | Op::IntUnary { .. }
        | Op::IntWide { .. }
        | Op::Convert { .. }
        | Op::Bitcast { .. }
        | Op::FloatSign { .. }
        | Op::FloatArith { .. }
        | Op::FloatToInt { .. }
        | Op::IntToFloat { .. }
        | Op::FloatConvert { .. }
        | Op::Splat { .. }
        | Op::Extract { .. }
        | Op::Insert { .. }
        | Op::VectorInt { .. }
        | Op::VectorUnary { .. }
        | Op::VectorCompare { .. }
        | Op::VectorSelect { .. }
        | Op::Shuffle { .. }
        | Op::VectorReduce { .. } => Ok(()),
        Op::FloatTest { dec, .. } | Op::FloatCompare { dec, .. } => check_variant(program, *dec),
        Op::IntChecked { option, .. } | Op::ConvertChecked { option, .. } => {
            check_variant(program, *option)
        }
        Op::IntCompare { dec, .. } => check_variant(program, *dec),
        Op::Equal { dec, .. } | Op::Unequal { dec, .. } => check_variant(program, *dec),
        Op::Make { variant, ctor, .. } => {
            check_variant(program, *variant)?;
            match program.variant(*variant).and_then(|def| def.ctor(*ctor)) {
                Some(_) => Ok(()),
                None => Err(unknown("constructor", *ctor)),
            }
        }
        Op::FieldAddr { of, field, .. } => {
            let Some(def) = program.layout(*of) else {
                return Err(unknown("layout", of.index()));
            };
            match def.fields.get(*field as usize) {
                Some(_) => Ok(()),
                None => Err(unknown("field", *field)),
            }
        }
        Op::ElemAddr { of, .. } => check_lay(program, of),
        Op::Load { ty, .. } => check_ty(program, *ty),
        Op::Store { .. }
        | Op::AtomicLoad { .. }
        | Op::AtomicStore { .. }
        | Op::AtomicRmw { .. }
        | Op::Fence { .. }
        | Op::Address { .. }
        | Op::Offset { .. }
        | Op::Expose { .. }
        | Op::FromExposed { .. }
        | Op::ByteOf { .. }
        | Op::NumberOf { .. }
        | Op::Freeze { .. }
        | Op::ThreadJoin { .. } => Ok(()),
        Op::ThreadCreate { entry, .. } => check_func(program, *entry),
        Op::AtomicExchange { dec, .. } => check_variant(program, *dec),
        Op::Call { func, .. } => check_func(program, *func),
        Op::CallCode {
            params, results, ..
        } => {
            for ty in params.iter().chain(results) {
                check_ty(program, *ty)?;
            }
            Ok(())
        }
        Op::CallSymbol { symbol, args } | Op::CallSymbolInto { symbol, args, .. } => {
            if program.symbol(*symbol).is_none() {
                return Err(unknown("symbol", symbol.index()));
            }
            for arg in args {
                if let CArg::Struct(id, _) = arg {
                    check_layout(program, *id)?;
                }
            }
            Ok(())
        }
    }
}

/// Says that a type names only what the program has.
fn check_ty(program: &Program, ty: Ty) -> Result<(), BuildError> {
    match ty {
        Ty::Variant(id) => check_variant(program, id),
        _ => Ok(()),
    }
}

/// Says that a variant is one the program has.
fn check_variant(program: &Program, id: VariantId) -> Result<(), BuildError> {
    match program.variant(id) {
        Some(_) => Ok(()),
        None => Err(unknown("variant", id.index())),
    }
}

/// Says that a place in memory names only what the program has.
fn check_lay(program: &Program, lay: &Lay) -> Result<(), BuildError> {
    check_depth(lay)?;
    match lay.innermost().0 {
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => check_ty(program, *ty),
        Lay::Struct(id) => check_layout(program, *id),
        Lay::Array { .. } | Lay::Unaligned(_) => Ok(()),
    }
}

/// Says that a struct layout is one the program has.
fn check_layout(program: &Program, id: LayoutId) -> Result<(), BuildError> {
    match program.layout(id) {
        Some(_) => Ok(()),
        None => Err(unknown("layout", id.index())),
    }
}

/// Says that a function is one the program has.
fn check_func(program: &Program, func: FuncId) -> Result<(), BuildError> {
    match program.function(func) {
        Some(_) => Ok(()),
        None => Err(unknown("function", func.index())),
    }
}

/// The error for an id no definition has.
fn unknown(what: &'static str, number: u32) -> BuildError {
    BuildError::Unknown { what, number }
}

/// An index as a `u32`. A program never has that many of anything, so the
/// saturation is not reachable; it only keeps this total.
fn as_index(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{IntOp, Wrap};

    /// Two constructors with no fields, the least a variant may have.
    fn two_ctors() -> Vec<CtorDef> {
        vec![
            CtorDef {
                name: "yes".to_string(),
                fields: Vec::new(),
                memory: None,
            },
            CtorDef {
                name: "no".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ]
    }

    /// `i64` inside `depth` arrays of two.
    fn nested(depth: usize) -> Lay {
        let mut lay = Lay::Leaf(Ty::I64);
        for _ in 0..depth {
            lay = Lay::array(lay, 2);
        }
        lay
    }

    #[test]
    fn an_array_nests_as_deep_as_the_text_form_reads_and_no_deeper() {
        let mut builder = Builder::new();
        assert!(
            builder
                .struct_layout("Deep", &[nested(MOST_ARRAY_DEPTH)])
                .is_ok()
        );
        assert_eq!(
            builder.struct_layout("Deeper", &[nested(MOST_ARRAY_DEPTH + 1)]),
            Err(BuildError::ArrayTooDeep)
        );
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the function is declared");
        let mut body = builder.function(func).expect("the body is open");
        body.block(&[]).expect("the block is made");
        assert!(body.op(Op::Slot(nested(MOST_ARRAY_DEPTH))).is_ok());
        assert_eq!(
            body.op(Op::Slot(nested(MOST_ARRAY_DEPTH + 1))),
            Err(BuildError::ArrayTooDeep)
        );
        assert_eq!(
            BuildError::ArrayTooDeep.to_string(),
            format!("an array nests at most {MOST_ARRAY_DEPTH} deep")
        );
        // What the builder takes, the text form reads back.
        let text = format!(
            "layout Deep = struct {{ {}i64{} }}\n",
            "[".repeat(MOST_ARRAY_DEPTH),
            "; 2]".repeat(MOST_ARRAY_DEPTH)
        );
        assert!(crate::rir::parse::parse_program(&text).is_ok());
    }

    #[test]
    fn a_block_gives_one_value_for_each_parameter() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", vec![Ty::I64])
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        let (entry, params) = body
            .block(&[Ty::I64, Ty::Ptr])
            .expect("the types are there");
        assert_eq!(entry, BlockId::new(0));
        assert_eq!(params, vec![ValueId::new(0), ValueId::new(1)]);
        assert_eq!(body.end(End::Return(vec![params[0]])), Ok(()));
        assert_eq!(body.finish(), Ok(()));
        let program = builder.finish().expect("every function has a block");
        let function = program.function(func).expect("the function is there");
        assert_eq!(function.params().len(), 2);
        assert_eq!(function.blocks.len(), 1);
    }

    #[test]
    fn an_op_gives_back_the_values_it_defines() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", vec![Ty::I64])
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        let (_, params) = body.block(&[Ty::I64]).expect("the types are there");
        let sum = body
            .op(Op::Int {
                op: IntOp::Add(Wrap::NotUnsigned),
                ty: Ty::I64,
                a: params[0],
                b: params[0],
            })
            .expect("add has one result");
        assert_eq!(sum, vec![ValueId::new(1)]);
        let nothing = body
            .op(Op::Store {
                to: params[0],
                value: sum[0],
                volatile: false,
                unaligned: false,
            })
            .expect("store has no result");
        assert!(nothing.is_empty());
        assert_eq!(body.end(End::Return(sum)), Ok(()));
        assert_eq!(body.finish(), Ok(()));
    }

    #[test]
    fn the_results_of_a_call_come_from_the_callee() {
        let mut builder = Builder::new();
        let two = builder
            .declare_function("two", vec![Ty::I64, Ty::Ptr])
            .expect("the name is free");
        let main = builder
            .declare_function("main", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(main).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        let results = body
            .op(Op::Call {
                func: two,
                args: Vec::new(),
            })
            .expect("the callee is declared");
        assert_eq!(results.len(), 2);
        assert_eq!(body.end(End::Return(Vec::new())), Ok(()));
        assert_eq!(body.finish(), Ok(()));
    }

    #[test]
    fn the_results_of_a_symbol_with_a_struct_are_its_leaves() {
        let mut builder = Builder::new();
        let node = builder
            .struct_layout("Node", &[Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)])
            .expect("the name is free");
        let make = builder
            .symbol("make_node", Vec::new(), Some(CType::Struct(node)))
            .expect("the name is free");
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        let results = body
            .op(Op::CallSymbol {
                symbol: make,
                args: vec![CArg::Struct(node, Vec::new())],
            })
            .expect("the symbol is declared");
        assert_eq!(results.len(), 2);
        assert_eq!(body.end(End::Return(Vec::new())), Ok(()));
        assert_eq!(body.finish(), Ok(()));
    }

    #[test]
    fn a_name_the_text_form_cannot_write_is_refused() {
        let mut builder = Builder::new();
        assert!(!is_name("has space"));
        assert!(!is_name(""));
        assert!(!is_name("2nd"));
        assert!(!is_name("i64"));
        assert!(is_name("_Node2"));
        assert_eq!(
            builder.variant("has space", two_ctors()),
            Err(BuildError::BadName {
                what: "variant",
                name: "has space".to_string(),
            })
        );
        assert!(builder.struct_layout("", &[]).is_err());
        assert!(builder.symbol("a-b", Vec::new(), None).is_err());
        assert!(builder.declare_function("i64", Vec::new()).is_err());
    }

    #[test]
    fn a_name_that_is_taken_is_refused() {
        let mut builder = Builder::new();
        builder
            .variant("Same", two_ctors())
            .expect("the name is free");
        assert_eq!(
            builder.variant("Same", two_ctors()),
            Err(BuildError::NameTaken {
                what: "variant",
                name: "Same".to_string(),
            })
        );
        // A variant and a struct layout share one namespace.
        assert_eq!(
            builder.struct_layout("Same", &[]),
            Err(BuildError::NameTaken {
                what: "layout",
                name: "Same".to_string(),
            })
        );
        builder
            .symbol("puts", vec![CType::Leaf(Ty::Ptr)], Some(CType::Int))
            .expect("the name is free");
        assert!(builder.symbol("puts", Vec::new(), None).is_err());
        builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        assert!(builder.declare_function("f", Vec::new()).is_err());
    }

    #[test]
    fn a_variant_of_fewer_than_two_constructors_is_refused() {
        let mut builder = Builder::new();
        assert_eq!(
            builder.variant("One", vec![]),
            Err(BuildError::TooFewCtors {
                name: "One".to_string(),
            })
        );
        assert!(
            builder
                .variant(
                    "One",
                    vec![CtorDef {
                        name: "only".to_string(),
                        fields: Vec::new(),
                        memory: None,
                    }]
                )
                .is_err()
        );
    }

    #[test]
    fn a_field_or_a_ctype_that_names_no_struct_is_refused() {
        let mut builder = Builder::new();
        assert_eq!(
            builder.struct_layout("Node", &[Lay::Struct(LayoutId::new(7))]),
            Err(BuildError::Unknown {
                what: "layout",
                number: 7,
            })
        );
        assert!(
            builder
                .symbol("f", vec![CType::Struct(LayoutId::new(0))], None)
                .is_err()
        );
        assert!(
            builder
                .variant(
                    "V",
                    vec![
                        CtorDef {
                            name: "a".to_string(),
                            fields: vec![Ty::Variant(VariantId::new(3))],
                            memory: None,
                        },
                        CtorDef {
                            name: "b".to_string(),
                            fields: Vec::new(),
                            memory: None,
                        },
                    ]
                )
                .is_err()
        );
    }

    #[test]
    fn two_cells_that_start_alike_are_two_places() {
        let mut builder = Builder::new();
        let word = || (Lay::Leaf(Ty::I64), vec![Datum::I64(0)]);
        let (lay, leaves) = word();
        let first = builder.cell(lay, leaves);
        assert_eq!(first, Ok(DataId::new(0)));
        let (lay, leaves) = word();
        assert_eq!(builder.cell(lay, leaves), Ok(DataId::new(1)));
        // A constant with the same values is neither of them, and a cell
        // names only what the program has, as a constant does.
        let (lay, leaves) = word();
        assert_eq!(builder.data(lay, leaves), Ok(DataId::new(2)));
        assert_eq!(
            builder.cell(Lay::Leaf(Ty::Ptr), vec![Datum::Data(DataId::new(9))]),
            Err(unknown("constant", 9))
        );
    }

    #[test]
    fn an_address_inside_static_data_names_what_the_program_has() {
        let mut builder = Builder::new();
        let pair = builder
            .struct_layout("Pair", &[Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)])
            .expect("the name is free");
        let cell = builder
            .cell(Lay::Struct(pair), vec![Datum::I64(1), Datum::I64(2)])
            .expect("the cell");
        let field = |base: Datum, of: LayoutId| Datum::Field {
            base: Box::new(base),
            of,
            field: 1,
        };
        let address = Lay::Leaf(Ty::Ptr);
        assert!(
            builder
                .data(address.clone(), vec![field(Datum::Data(cell), pair)])
                .is_ok()
        );
        let element = Datum::Elem {
            base: Box::new(field(Datum::Data(cell), pair)),
            of: Lay::Leaf(Ty::I64),
            index: 0,
        };
        assert!(builder.data(address.clone(), vec![element]).is_ok());
        // The struct, the symbol and what an element holds are the
        // program's.
        assert_eq!(
            builder.data(
                address.clone(),
                vec![field(Datum::Data(cell), LayoutId::new(7))]
            ),
            Err(unknown("layout", 7))
        );
        assert_eq!(
            builder.data(
                address.clone(),
                vec![field(Datum::Data(DataId::new(9)), pair)]
            ),
            Err(unknown("constant", 9))
        );
        assert_eq!(
            builder.data(address, vec![Datum::Declared(DeclaredId::new(3))]),
            Err(unknown("declared value", 3))
        );
    }

    #[test]
    fn a_constant_is_added_once_and_names_what_the_program_has() {
        let mut builder = Builder::new();
        let point = builder
            .struct_layout("Point", &[Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)])
            .expect("the name is free");
        let values = || vec![Datum::I64(3), Datum::I64(4)];
        let first = builder.data(Lay::Struct(point), values());
        assert_eq!(first, Ok(DataId::new(0)));
        // The same values at the same layout are the same constant.
        assert_eq!(builder.data(Lay::Struct(point), values()), first);
        let other = builder.data(Lay::Struct(point), vec![Datum::I64(3), Datum::I64(5)]);
        assert_eq!(other, Ok(DataId::new(1)));
        assert_eq!(
            builder.data(Lay::Leaf(Ty::Ptr), vec![Datum::Data(DataId::new(1))]),
            Ok(DataId::new(2))
        );
        let unknown = |what, number| Err(BuildError::Unknown { what, number });
        assert_eq!(
            builder.data(Lay::Leaf(Ty::Ptr), vec![Datum::Data(DataId::new(9))]),
            unknown("constant", 9)
        );
        assert_eq!(
            builder.data(Lay::Leaf(Ty::Ptr), vec![Datum::String(StringId::new(0))]),
            unknown("string", 0)
        );
        assert_eq!(
            builder.data(Lay::Leaf(Ty::Code), vec![Datum::Code(FuncId::new(0))]),
            unknown("function", 0)
        );
        assert_eq!(
            builder.data(Lay::Struct(LayoutId::new(4)), Vec::new()),
            unknown("layout", 4)
        );
        let made = Datum::Make {
            variant: VariantId::new(0),
            ctor: 0,
            fields: Vec::new(),
        };
        assert_eq!(
            builder.data(Lay::Leaf(Ty::I64), vec![made]),
            unknown("variant", 0)
        );
        assert_eq!(builder.program().data.len(), 3);
    }

    #[test]
    fn scratch_blocks_are_handed_back_and_change_no_function() {
        let mut builder = Builder::new();
        let mut scratch = builder.scratch();
        scratch.block(&[]).expect("an entry with no parameter");
        let value = scratch.op(Op::ConstI64(7)).expect("a constant");
        scratch
            .end(End::Return(value.clone()))
            .expect("the block ends");
        let blocks = scratch.into_blocks().expect("the blocks are whole");
        assert_eq!(blocks.len(), 1);
        assert_eq!(blocks[0].end, End::Return(value));
        assert!(builder.program().functions.is_empty());
        // They are the blocks of no function, so there is none to write.
        let mut scratch = builder.scratch();
        scratch.block(&[]).expect("an entry with no parameter");
        scratch.end(End::Unreachable).expect("the block ends");
        assert_eq!(scratch.finish(), Err(BuildError::NoBlockOpen));
        // A block with no end is named, as in a function.
        let mut scratch = builder.scratch();
        scratch.block(&[]).expect("an entry with no parameter");
        assert_eq!(scratch.into_blocks(), Err(BuildError::NoEnd { block: 0 }));
    }

    #[test]
    fn an_op_after_the_end_of_a_block_is_refused() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        body.end(End::Return(Vec::new())).expect("the first end");
        assert_eq!(body.op(Op::ConstI64(1)), Err(BuildError::NoBlockOpen));
        body.at(BlockId::new(0)).expect("the block is there");
        assert_eq!(
            body.op(Op::ConstI64(1)),
            Err(BuildError::AfterEnd { block: 0 })
        );
        assert_eq!(
            body.end(End::Unreachable),
            Err(BuildError::SecondEnd { block: 0 })
        );
    }

    #[test]
    fn a_block_without_an_end_names_the_block() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        body.end(End::Unreachable).expect("the entry ends");
        body.block(&[]).expect("a second block");
        assert_eq!(body.finish(), Err(BuildError::NoEnd { block: 1 }));
        // The function is as it was: `finish` wrote nothing.
        let program = builder.program();
        assert!(
            program
                .function(func)
                .is_some_and(|function| function.blocks.is_empty())
        );
    }

    #[test]
    fn a_function_whose_body_is_built_twice_is_refused() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        body.end(End::Unreachable).expect("the entry ends");
        body.finish().expect("the body is whole");
        assert_eq!(
            builder.function(func).err(),
            Some(BuildError::Twice {
                name: "f".to_string(),
            })
        );
    }

    #[test]
    fn a_function_with_no_block_is_refused_at_the_end() {
        let mut builder = Builder::new();
        builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        assert_eq!(
            builder.finish(),
            Err(BuildError::NoBlocks {
                name: "f".to_string(),
            })
        );
    }

    #[test]
    fn facts_of_the_wrong_length_are_refused() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[Ty::Ptr, Ty::I64]).expect("two parameters");
        let one = ParamFacts {
            noalias: true,
            ..ParamFacts::default()
        };
        assert_eq!(
            body.set_facts(FunctionFacts {
                total: true,
                params: vec![one],
                nonnull_result: false,
                ..FunctionFacts::default()
            }),
            Err(BuildError::WrongFacts { want: 2, got: 1 })
        );
        // Facts that say nothing come out empty, so a program has one form.
        body.set_facts(FunctionFacts {
            total: true,
            params: vec![ParamFacts::default(), ParamFacts::default()],
            nonnull_result: false,
            ..FunctionFacts::default()
        })
        .expect("the length is right");
        body.end(End::Unreachable).expect("the entry ends");
        body.finish().expect("the body is whole");
        let program = builder.finish().expect("every function has a block");
        let function = program.function(func).expect("the function is there");
        assert!(function.facts.total);
        assert!(function.facts.params.is_empty());
    }

    #[test]
    fn facts_and_a_cycle_reach_the_function() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[Ty::Ptr]).expect("one parameter");
        body.set_cycle(2);
        body.set_facts(FunctionFacts {
            total: true,
            params: vec![ParamFacts {
                noalias: true,
                readonly: false,
                nonnull: true,
                dereferenceable: 64,
                power_of_two: false,
            }],
            nonnull_result: false,
            ..FunctionFacts::default()
        })
        .expect("one entry for one parameter");
        body.end(End::Unreachable).expect("the entry ends");
        body.finish().expect("the body is whole");
        let program = builder.finish().expect("every function has a block");
        let function = program.function(func).expect("the function is there");
        assert_eq!(function.cycle, Some(2));
        assert!(function.facts.total);
        assert_eq!(function.facts.params.len(), 1);
    }

    #[test]
    fn an_op_with_an_unknown_id_is_refused() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]).expect("an entry with no parameter");
        assert_eq!(
            body.op(Op::Call {
                func: FuncId::new(7),
                args: Vec::new(),
            }),
            Err(BuildError::Unknown {
                what: "function",
                number: 7,
            })
        );
        assert!(body.op(Op::ConstString(StringId::new(0))).is_err());
        assert!(
            body.op(Op::FieldAddr {
                base: ValueId::new(0),
                of: LayoutId::new(0),
                field: 0,
            })
            .is_err()
        );
        assert!(
            body.end(End::Jump {
                to: BlockId::new(4),
                args: Vec::new()
            })
            .is_err()
        );
        assert_eq!(body.end(End::Unreachable), Ok(()));
        assert_eq!(body.finish(), Ok(()));
        let entry = builder
            .program()
            .function(func)
            .and_then(Function::entry)
            .expect("the entry is there");
        assert!(entry.insts.is_empty());
    }

    #[test]
    fn a_field_that_the_struct_does_not_have_is_refused() {
        let mut builder = Builder::new();
        let node = builder
            .struct_layout("Node", &[Lay::Leaf(Ty::I64)])
            .expect("the name is free");
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        let (_, params) = body.block(&[Ty::Ptr]).expect("one parameter");
        assert_eq!(
            body.op(Op::FieldAddr {
                base: params[0],
                of: node,
                field: 1,
            }),
            Err(BuildError::Unknown {
                what: "field",
                number: 1,
            })
        );
    }

    #[test]
    fn a_later_block_is_opened_again_by_its_id() {
        let mut builder = Builder::new();
        let func = builder
            .declare_function("f", Vec::new())
            .expect("the name is free");
        let mut body = builder.function(func).expect("the function was declared");
        let (entry, _) = body.block(&[]).expect("an entry with no parameter");
        let (next, _) = body.block(&[Ty::I64]).expect("a block with one parameter");
        body.end(End::Return(Vec::new())).expect("the block ends");
        body.at(entry).expect("the entry is there");
        let value = body.op(Op::ConstI64(3)).expect("const has one result");
        body.end(End::Jump {
            to: next,
            args: value,
        })
        .expect("the entry ends");
        assert!(body.at(BlockId::new(9)).is_err());
        assert_eq!(body.finish(), Ok(()));
    }

    #[test]
    fn an_unknown_function_has_no_builder() {
        let mut builder = Builder::new();
        assert!(builder.function(FuncId::new(0)).is_err());
        assert!(builder.set_main(FuncId::new(0)).is_err());
    }
}
