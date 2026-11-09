//! One function of the RIR as an LLVM function: its signature, its blocks,
//! the `phi` of each block parameter, its instructions and its end.
//!
//! A value of the RIR is a list of LLVM operands: one for a scalar or a variant
//! with no field, the tag and then the slots for a variant with fields. A value
//! of one scalar is `%vN` and a value of several is `%vN.0`, `%vN.1` and so on.
//! Everything that carries a value carries every one of its scalars, in order.
//!
//! A constant of the RIR is not an instruction here. LLVM has no instruction
//! that moves one, so a `const`, a `null`, a string, a code address, a `sizeof`
//! and a `make` are operands: [`constants`] gives each of them its text once,
//! and every use writes that text.
//!
//! A `byte` is written under a name of its own, [`BYTE`], which the module
//! spells once it is whole as the LLVM in use does. It is the one scalar
//! that is not said to be `noundef` (`lang.md` 5).
//!
//! A `slot` is an `alloca` of the entry block, so it lives for the call. An
//! `alloca` of the RIR is a dynamic `alloca` where it stands; the block it
//! stands in saves the stack pointer before the first one, and every edge that
//! leaves the blocks that block dominates, or comes back to it, restores it.
//! The address of such an array is a word that may go past those blocks, as
//! the address of a slot may outlive the call: nothing loads or stores
//! through it there (`lang.md` 4.2).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::abi::{
    Crossing, Crossings, Pass, Word, block_type, parameter_words, result_words, sret_parameter,
    struct_parameters, struct_result, whole_type, word_offset, words_stay_whole,
};
use crate::layout::{Layouts, Target};
use crate::llvm::atomic::{barrier_after_store, barrier_before_read, branch_on_read, order_text};
use crate::llvm::facts::{
    function_attributes, parameter_attributes, powers_of_two, proof_facts_written, result_address,
    result_attributes,
};
use crate::llvm::intrinsic::{
    Checked, FloatRounded, FloatSign, Intrinsic, OnBits, Precision, Sign, Used, Width,
    checked_overflow, on_bits, on_lanes,
};
use crate::llvm::memory::{At, Mem, Step, align_of, elem_addr, field_addr, splits};
use crate::llvm::text::Names;
use crate::llvm::ty::{
    RESULT_ADDRESS, VariantKind, ctype_extension, ctype_is_a_bit, ctype_text, direct_parameter,
    no_code_across_c, result_types, results_defined, results_text, returns_through_memory,
    scalar_types, scalars_defined, scalars_of, symbol_crossings, ty_text, variant_def,
    variant_kind,
};
use crate::llvm::variant::{
    BYTE, WORD, defined, fields_of, integer_kind, make_operands, slots_of, vector_constant,
    vector_kind,
};
use crate::llvm::{Dialect, EmitError, EmitOptions};
use crate::rir::build::is_name;
use crate::rir::int::{number, range};
use crate::rir::verify::{Dominators, successors};
use crate::rir::{
    Block, BlockId, CArg, CType, CheckedOp, End, FloatArith, FuncId, Function, Inst, IntOp, Lay,
    Op, Order, ParamFacts, Program, SignOp, Symbol, SymbolId, Ty, UnaryOp, ValueId, VariantId,
    WideOp, Wrap,
};

/// What the module gathers while its functions are written: everything that is
/// declared once at its top.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Collected {
    /// The C functions that are called, by the index of their id. A set sorted
    /// by id, so the declarations come out in the order the program declares
    /// the symbols.
    pub symbols: BTreeSet<u32>,
    /// The LLVM intrinsics that are called.
    pub intrinsics: Used,
    /// The functions a thread is made to run, by the index of their id. C
    /// calls each through an entry of its own convention.
    pub thread_entries: BTreeSet<u32>,
}

/// The LLVM IR of one function, with the comment line that names it. What the
/// function calls is added to `collected`.
pub fn function_text(
    program: &Program,
    layouts: &Layouts,
    (options, dialect): (EmitOptions, Dialect),
    function: &Function,
    collected: &mut Collected,
) -> Result<String, EmitError> {
    let mut func = Func::new(program, layouts, options, function, collected)?;
    func.dialect = dialect;
    func.run()
}

/// The calling convention of a function: one recursion cycle shares one, and
/// `musttail` needs it to be `tailcc`.
pub fn convention(function: &Function) -> &'static str {
    match function.cycle {
        Some(_) => "tailcc",
        None => "fastcc",
    }
}

/// One edge into a block: where it comes from and what it carries. A `switch`
/// with two arms to one block makes two edges, which is what LLVM counts.
enum Edge {
    /// A jump, or an arm of a `switch` whose constructor holds nothing: it
    /// comes straight from the block it leaves.
    Jump {
        /// The block it leaves.
        from: usize,
        /// What it carries.
        args: Vec<ValueId>,
    },
    /// An arm of a `switch` whose constructor holds fields. One predecessor
    /// cannot give one `phi` two values, so the arm goes through an edge block
    /// of its own, which carries the fields of that constructor.
    Arm {
        /// The block the `switch` is in.
        from: usize,
        /// The variant it takes apart.
        on: ValueId,
        /// The constructor of the arm.
        ctor: u32,
    },
}

/// The label of the edge block of one arm of a `switch`.
fn arm_label(from: usize, ctor: u32) -> String {
    format!("b{from}.arm{ctor}")
}

/// Where one call puts the results of a callee that gives them back through
/// memory: an `alloca` of the caller, one for each such call site.
struct Landing {
    /// The name of the `alloca`, which the entry block makes.
    address: String,
    /// The literal struct the results make.
    whole: String,
}

/// The blocks of memory one call of a C function hands a struct over in, and
/// takes one back in. Each is an `alloca` of the entry block, one for each
/// call site, since the callee may write to the copy it was given.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Places {
    /// The `alloca` of each argument that crosses as a struct, by the number of
    /// the argument.
    args: BTreeMap<usize, String>,
    /// The `alloca` the result comes back in, when it is a struct.
    result: Option<String>,
}

/// Where the result of one call of a C function goes.
enum Back {
    /// The function gives nothing back.
    None,
    /// One leaf, an `Integer` or a variant with no field comes back in a register.
    Direct(CType),
    /// The words of a struct come back in registers and are written into the
    /// block of memory its leaves are then read out of.
    Words {
        /// The LLVM type of each word.
        words: Vec<Word>,
        /// The byte each word sits at in the block.
        offsets: Vec<u64>,
        /// The LLVM type the call gives back.
        whole: String,
        /// The block of memory the words are written into.
        place: String,
    },
    /// A struct comes back written into the block of memory the call handed
    /// the callee.
    Block(String),
}

/// One call, ready to be written.
struct CallText {
    /// `call fastcc`, `call tailcc`, `musttail call tailcc`, or `call` for a C
    /// function.
    head: String,
    /// What it gives back: `void`, one type, or a literal struct.
    ret: String,
    /// The parameters of a C function written with `...`, as the call names
    /// them after `ret`: `(ptr, i32, ...)`. Empty for any other function,
    /// whose type LLVM reads off its arguments. LLVM passes what comes after
    /// the fixed ones as the target passes the arguments of `...` only when
    /// the call says so (`lang.md` 5).
    shape: String,
    /// How the C ABI extends what it gives back, `zeroext` or `signext`, or
    /// nothing.
    extension: &'static str,
    /// Whether the result is `noundef`. What C gives back never is, because
    /// that would be a claim about foreign code.
    noundef: bool,
    /// What is called: `@f.NAME`, `@NAME`, or the value of a code address.
    target: String,
    /// The arguments, each with its type.
    args: String,
}

impl CallText {
    /// The call as LLVM reads it, with nothing bound to it yet.
    fn text(&self) -> String {
        let attribute = if self.noundef && self.ret != "void" && !self.ret.contains(BYTE) {
            "noundef "
        } else {
            ""
        };
        let extension = match self.extension {
            "" => String::new(),
            extension => format!("{extension} "),
        };
        format!(
            "{} {attribute}{extension}{}{} {}({})",
            self.head, self.ret, self.shape, self.target, self.args
        )
    }
}

/// Everything the emission of one function reads and keeps.
struct Func<'a> {
    program: &'a Program,
    layouts: &'a Layouts,
    options: EmitOptions,
    /// What the LLVM that reads the text has.
    dialect: Dialect,
    function: &'a Function,
    /// The type of every value the function defines.
    types: BTreeMap<u32, Ty>,
    /// The operands of every value that writes no instruction, by the number of
    /// the value.
    constants: BTreeMap<u32, Vec<String>>,
    /// The edges into each block, by the number of the block.
    edges: Vec<Vec<Edge>>,
    /// The label the end of each block stands in. It is the block itself unless
    /// a load or a store of a variant split the block in two.
    ends: Vec<String>,
    /// True when this function writes its results to the address it is given.
    through_memory: bool,
    /// The `alloca` lines the entry block makes, in the order they were made.
    allocas: Vec<String>,
    /// Where each call that gives its results back through memory puts them,
    /// by the number of the call's first result.
    landings: BTreeMap<u32, Landing>,
    /// The blocks of memory each call of a C function needs, in the order the
    /// calls stand in the function.
    places: Vec<Places>,
    /// How many calls of a C function have been written, which is the entry of
    /// `places` the next one reads.
    symbols_written: usize,
    names: Names,
    collected: &'a mut Collected,
    /// The block being written, for the messages.
    at: usize,
    /// The label being written: the block, or the last one a load or a store of
    /// a variant opened.
    here: String,
    /// The blocks that make an array on the stack, by number.
    saves: BTreeSet<usize>,
    /// The dominators of the blocks, which say where the stack is restored.
    dom: Dominators,
    /// True once the block being written has saved the stack pointer.
    saved: bool,
}

impl<'a> Func<'a> {
    /// Reads the function and works out what the text needs before it writes
    /// anything.
    fn new(
        program: &'a Program,
        layouts: &'a Layouts,
        options: EmitOptions,
        function: &'a Function,
        collected: &'a mut Collected,
    ) -> Result<Func<'a>, EmitError> {
        // Every name of the program goes into the text, so a name the text
        // form cannot write is a name LLVM may not read either.
        if !is_name(&function.name) {
            return Err(EmitError::Broken(format!(
                "the name {:?} is not one the text form can write",
                function.name
            )));
        }
        if function.blocks.is_empty() {
            return Err(EmitError::Broken(format!(
                "the function `{}` has no block",
                function.name
            )));
        }
        let types = program.value_types(function);
        let constants = constants(program, layouts, &types, function)?;
        check_arms(program, &types, function)?;
        let edges = edges(program, &types, function)?;
        let ends = ends(program, layouts, &types, function);
        // The `alloca` of a call has to stand in the entry block, so the names
        // are taken before anything is written.
        let mut names = Names::new();
        let mut allocas = Vec::new();
        let landings = landings(program, function, &mut names, &mut allocas)?;
        // The block of memory a struct crosses to C in is an `alloca` of the
        // entry block for the same reason, so it is made here too. It comes
        // after the landings, so a function with no such call keeps its names.
        let places = places(program, layouts, function, &mut names, &mut allocas);
        // A slot lives for the call, so it is an `alloca` of the entry block
        // too, and its address is the value itself.
        for block in &function.blocks {
            for inst in &block.insts {
                if let Op::Slot(lay) = &inst.op {
                    let [value] = inst.results.as_slice() else {
                        return Err(EmitError::Broken(format!(
                            "in `{}`: a slot defines one value and {} are named",
                            function.name,
                            inst.results.len()
                        )));
                    };
                    allocas.push(format!(
                        "  %v{} = {}",
                        value.index(),
                        stack_array(layouts, lay, None, &function.name)?
                    ));
                }
            }
        }
        let saves: BTreeSet<usize> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| {
                block
                    .insts
                    .iter()
                    .any(|inst| matches!(inst.op, Op::Alloca { .. }))
            })
            .map(|(index, _)| index)
            .collect();
        let dom = Dominators::of(&successors(function));
        Ok(Func {
            program,
            layouts,
            options,
            dialect: Dialect::default(),
            function,
            types,
            constants,
            edges,
            ends,
            through_memory: returns_through_memory(program, function)?,
            allocas,
            landings,
            places,
            symbols_written: 0,
            names,
            collected,
            at: 0,
            here: "b0".to_string(),
            saves,
            dom,
            saved: false,
        })
    }

    /// The whole function.
    fn run(&mut self) -> Result<String, EmitError> {
        let function = self.function;
        let mut out = String::new();
        let _ = writeln!(out, "; function {}", function.name);
        let _ = writeln!(out, "{} {{", self.signature()?);
        for (index, block) in function.blocks.iter().enumerate() {
            self.at = index;
            self.block(&mut out, index, block)?;
        }
        out.push_str("}\n");
        Ok(out)
    }

    /// The head of the function: its linkage, its convention, what it gives
    /// back, what it takes, and the facts that hold of every function.
    fn signature(&self) -> Result<String, EmitError> {
        let program = self.program;
        let function = self.function;
        // A function that writes its results to an address gives nothing back
        // and takes that address first. There is no `sret` on it: that
        // attribute carries a C ABI meaning this does not want.
        let ret = if self.through_memory {
            "void".to_string()
        } else {
            results_text(program, &function.results)?
        };
        let mut out = String::from("define internal ");
        let _ = write!(out, "{} ", convention(function));
        // A result that holds a byte, or a slot of a variant that some
        // constructor leaves alone, is not said to be defined (`lang.md` 5).
        if ret != "void" && !ret.contains(BYTE) && results_defined(program, &function.results)? {
            out.push_str("noundef ");
        }
        if !self.through_memory {
            out.push_str(result_attributes(function, self.options)?);
        }
        let _ = write!(out, "{ret} @f.{}(", function.name);
        let mut written = 0;
        if self.through_memory {
            // The attributes of `%ret` are facts of the construction, so they
            // stand with the facts on and off.
            let _ = write!(out, "{}", result_address(RESULT_ADDRESS));
            written += 1;
        }
        let attributes = parameter_attributes(program, function, self.options)?;
        for (index, (value, _)) in function.params().iter().enumerate() {
            // A parameter of the RIR is one LLVM parameter for each of its
            // scalars, and the facts of `FunctionFacts::params` go on every
            // scalar of the parameter they belong to. Only an address carries
            // one, and an address is one scalar.
            let fact = match attributes.get(index) {
                Some(found) => found.as_str(),
                None => "",
            };
            for (kind, name, attribute) in self.typed_defined(*value)? {
                if written > 0 {
                    out.push_str(", ");
                }
                written += 1;
                let _ = write!(out, "{kind}{attribute}{fact} {name}");
            }
        }
        let _ = write!(
            out,
            "){} nounwind",
            function_attributes(function, self.options)
        );
        Ok(out)
    }

    /// One block: its label, the `phi` of each parameter, its instructions and
    /// its end. The entry block makes every `alloca` of the function first, so
    /// that none of them stands after a call.
    fn block(&mut self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        let _ = writeln!(out, "b{index}:");
        self.here = format!("b{index}");
        self.saved = false;
        if index == 0 {
            for line in &self.allocas {
                let _ = writeln!(out, "{line}");
            }
            self.assume_powers(out)?;
        }
        self.phis(out, index, block)?;
        for (number, inst) in block.insts.iter().enumerate() {
            self.inst(out, number, inst)?;
        }
        // Every other block that jumps here writes the label this end stands
        // in, so the two have to be the same.
        match self.ends.get(index) {
            Some(label) if *label == self.here => {}
            _ => {
                return Err(self.broken(format!(
                    "this block ends in {} and the blocks that come here were told something else",
                    self.here
                )));
            }
        }
        self.end(out, index, block)
    }

    /// An assume that each parameter said to be a power of two has one bit
    /// set, in the form LLVM reads a power of two from.
    fn assume_powers(&mut self, out: &mut String) -> Result<(), EmitError> {
        let params = self.function.params();
        for index in powers_of_two(self.function, self.options)? {
            let Some(&(value, ty)) = params.get(index) else {
                return Err(self.broken(format!("no parameter {index} is a power of two")));
            };
            self.assume_power(out, value, ty)?;
        }
        Ok(())
    }

    /// An assume that `value`, an integer of type `ty`, has one bit set.
    fn assume_power(&mut self, out: &mut String, value: ValueId, ty: Ty) -> Result<(), EmitError> {
        let width = ty
            .bits()
            .and_then(Width::of_bits)
            .ok_or_else(|| self.broken("a power of two at no width"))?;
        let operand = self.operand(value)?;
        let (count, one) = (self.names.take(), self.names.take());
        self.collected
            .intrinsics
            .add(Intrinsic::Integer(OnBits::Ctpop, width));
        self.collected.intrinsics.add(Intrinsic::Assume);
        let kind = width.text();
        let _ = writeln!(
            out,
            "  {count} = call {kind} @llvm.ctpop.{kind}({kind} {operand})"
        );
        let _ = writeln!(out, "  {one} = icmp eq {kind} {count}, 1");
        let _ = writeln!(out, "  call void @llvm.assume(i1 {one})");
        Ok(())
    }

    /// The facts an `assume` states of a value: a power of two as at the
    /// entry, and what an address is as the operand bundles of
    /// `llvm.assume`, which LLVM reads as it reads the attributes of a
    /// parameter. With the facts off it is nothing.
    fn assume(
        &mut self,
        out: &mut String,
        inst: &Inst,
        value: ValueId,
        facts: &ParamFacts,
    ) -> Result<(), EmitError> {
        self.no_result(inst, "assume")?;
        if !proof_facts_written(self.options) {
            return Ok(());
        }
        if facts.power_of_two {
            let ty = self.ty_of(value)?;
            self.assume_power(out, value, ty)?;
        }
        let mut bundles = Vec::new();
        if facts.nonnull || facts.dereferenceable != 0 {
            self.wants(value, Ty::Ptr, "assume")?;
            let operand = self.operand(value)?;
            if facts.nonnull {
                bundles.push(format!("\"nonnull\"(ptr {operand})"));
            }
            if facts.dereferenceable != 0 {
                let bytes = facts.dereferenceable;
                bundles.push(format!("\"dereferenceable\"(ptr {operand}, i64 {bytes})"));
            }
        }
        if !bundles.is_empty() {
            self.collected.intrinsics.add(Intrinsic::Assume);
            let _ = writeln!(
                out,
                "  call void @llvm.assume(i1 true) [ {} ]",
                bundles.join(", ")
            );
        }
        Ok(())
    }

    /// The parameters of a block, as one `phi` for each of their scalars. The
    /// entry takes the parameters of the function instead, and LLVM forbids a
    /// jump to it.
    fn phis(&self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        let edges: &[Edge] = match self.edges.get(index) {
            Some(found) => found,
            None => &[],
        };
        if index == 0 {
            if !edges.is_empty() {
                return Err(self.broken("the entry block b0 is jumped to"));
            }
            return Ok(());
        }
        if block.params.is_empty() {
            return Ok(());
        }
        if edges.is_empty() {
            return Err(self.broken(format!(
                "the block b{index} takes parameters and nothing goes to it"
            )));
        }
        // What each edge carries, one list of operands for each parameter of
        // the block, with the label LLVM sees it come from.
        let mut arrivals: Vec<(String, Vec<Vec<String>>)> = Vec::with_capacity(edges.len());
        for edge in edges {
            arrivals.push(self.arrival(index, edge, block.params.len())?);
        }
        for (slot, (value, ty)) in block.params.iter().enumerate() {
            let kinds = scalar_types(self.program, *ty)?;
            let names = names_for(*value, kinds.len());
            for (scalar, (name, kind)) in names.iter().zip(&kinds).enumerate() {
                let mut line = format!("  {name} = phi {kind}");
                // One entry for each edge: two arms of one `switch` to one
                // block are two edges, and LLVM counts them both.
                for (number, (label, args)) in arrivals.iter().enumerate() {
                    let operand = args
                        .get(slot)
                        .and_then(|list| list.get(scalar))
                        .ok_or_else(|| {
                            self.broken(format!(
                                "what goes to the block b{index} from {label} is short of an argument"
                            ))
                        })?;
                    let separator = if number > 0 { "," } else { "" };
                    let _ = write!(line, "{separator} [ {operand}, %{label} ]");
                }
                let _ = writeln!(out, "{line}");
            }
        }
        Ok(())
    }

    /// What one edge carries into a block: the label it comes from and the
    /// operands of each parameter.
    fn arrival(
        &self,
        index: usize,
        edge: &Edge,
        params: usize,
    ) -> Result<(String, Vec<Vec<String>>), EmitError> {
        match edge {
            Edge::Jump { from, args } => {
                if args.len() != params {
                    return Err(self.broken(format!(
                        "what goes to the block b{index} from b{from} takes {params} values and has {}",
                        args.len()
                    )));
                }
                let mut found = Vec::with_capacity(args.len());
                for value in args {
                    found.push(self.operands(*value)?);
                }
                let label = self.end_label(*from)?;
                Ok((label, found))
            }
            Edge::Arm { from, on, ctor } => {
                let Ty::Variant(id) = self.ty_of(*on)? else {
                    return Err(self.broken(format!(
                        "the switch is on v{}, which is not a variant",
                        on.index()
                    )));
                };
                let operands = self.operands(*on)?;
                let found = fields_of(self.program, id, *ctor, &operands)?;
                if found.len() != params {
                    return Err(self.broken(format!(
                        "the constructor {ctor} carries {} fields into the block b{index}, which takes {params}",
                        found.len()
                    )));
                }
                Ok((arm_label(*from, *ctor), found))
            }
        }
    }

    /// One instruction.
    fn inst(&mut self, out: &mut String, number: usize, inst: &Inst) -> Result<(), EmitError> {
        match &inst.op {
            // These are operands, not instructions: `constants` gave each one
            // its text, so there is nothing to write.
            Op::ConstI64(_)
            | Op::Const { .. }
            | Op::ConstVector { .. }
            | Op::ConstNull
            | Op::ConstString(_)
            | Op::ConstData(_)
            | Op::ConstDeclared(_)
            | Op::ConstCode(_)
            | Op::SizeOf(_)
            | Op::Make { .. } => Ok(()),
            Op::Int { op, ty, a, b } => self.int(out, inst, *op, *ty, *a, *b),
            Op::IntUnary { op, ty, a } => self.int_unary(out, inst, *op, *ty, *a),
            Op::IntWide {
                op,
                ty,
                a,
                b,
                carry,
            } => self.int_wide(out, inst, (*op, *ty), (*a, *b, *carry)),
            Op::IntChecked {
                op,
                signed,
                ty,
                a,
                b,
                option,
            } => self.int_checked(out, inst, (*op, *signed, *ty), (*a, *b), *option),
            Op::IntCompare { op, ty, a, b, dec } => {
                let result = self.one_result(inst)?;
                let kind = self.integer(*ty, "compare")?;
                self.decision(*dec)?;
                self.wants(*a, *ty, "compare")?;
                self.wants(*b, *ty, "compare")?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                // Constructor 0 is the one the comparison holds for and its
                // value is 0, so the condition is turned around.
                let condition = op.negated();
                let _ = writeln!(
                    out,
                    "  %v{result} = icmp {condition} {kind} {left}, {right}"
                );
                Ok(())
            }
            Op::Bitcast { .. }
            | Op::FloatSign { .. }
            | Op::FloatArith { .. }
            | Op::FloatTest { .. }
            | Op::FloatCompare { .. }
            | Op::FloatToInt { .. }
            | Op::IntToFloat { .. }
            | Op::FloatConvert { .. } => self.float_op(out, inst),
            Op::Splat { .. }
            | Op::Extract { .. }
            | Op::Insert { .. }
            | Op::VectorInt { .. }
            | Op::VectorUnary { .. }
            | Op::VectorCompare { .. }
            | Op::VectorSelect { .. }
            | Op::Shuffle { .. }
            | Op::VectorReduce { .. } => self.vector_op(out, inst),
            Op::Convert {
                from,
                signed,
                to,
                a,
            } => {
                let result = self.one_result(inst)?;
                self.wants(*a, *from, "convert")?;
                let operand = self.operand(*a)?;
                let line = self.conversion(*from, *signed, *to, &operand)?;
                let _ = writeln!(out, "  %v{result} = {line}");
                Ok(())
            }
            Op::ConvertChecked {
                from,
                from_signed,
                to,
                to_signed,
                a,
                option,
            } => self.convert_checked(
                out,
                inst,
                (*from, *from_signed),
                (*to, *to_signed),
                *a,
                *option,
            ),
            Op::Equal { a, b, dec } => self.equal(out, inst, (*a, *b, *dec), "ne"),
            Op::Unequal { a, b, dec } => self.equal(out, inst, (*a, *b, *dec), "eq"),
            Op::FieldAddr { base, of, field } => {
                let result = self.one_result(inst)?;
                self.wants(*base, Ty::Ptr, "fieldaddr")?;
                let layout = self.layouts.of_struct(*of).ok_or_else(|| {
                    self.broken(format!("no struct layout has the id {}", of.index()))
                })?;
                let offset = layout.offset(*field).ok_or_else(|| {
                    self.broken(format!("the layout {} has no field {field}", of.index()))
                })?;
                let base = self.operand(*base)?;
                // `inbounds` stands whenever the facts are on: the path the
                // permission lowering wrote is the proof.
                out.push_str(&field_addr(
                    &format!("%v{result}"),
                    &base,
                    offset,
                    proof_facts_written(self.options),
                ));
                Ok(())
            }
            Op::ElemAddr {
                base,
                of,
                index,
                in_bounds,
            } => {
                let result = self.one_result(inst)?;
                self.wants(*base, Ty::Ptr, "elemaddr")?;
                self.wants(*index, Ty::I64, "elemaddr")?;
                let size = self
                    .layouts
                    .of_lay(of)
                    .ok_or_else(|| self.broken("this elemaddr is of nothing the program has"))?
                    .size;
                let base = self.operand(*base)?;
                let index = self.operand(*index)?;
                out.push_str(&elem_addr(
                    &format!("%v{result}"),
                    &base,
                    size,
                    &index,
                    *in_bounds && proof_facts_written(self.options),
                ));
                Ok(())
            }
            Op::Load {
                from,
                ty,
                volatile,
                unaligned,
            } => self.load(out, number, inst, *from, *ty, (*volatile, *unaligned)),
            Op::Store {
                to,
                value,
                volatile,
                unaligned,
            } => self.store(out, number, inst, (*to, *value), (*volatile, *unaligned)),
            Op::AtomicLoad { from, order } => {
                let result = self.one_result(inst)?;
                self.wants(*from, Ty::Ptr, "atomicload")?;
                let from = self.operand(*from)?;
                barrier_before_read(out, self.layouts.target(), *order);
                let _ = writeln!(
                    out,
                    "  %v{result} = load atomic i64, ptr {from} {}, align 8",
                    order_text(*order)
                );
                if !order.acquires() {
                    branch_on_read(out, self.layouts.target(), &format!("%v{result}"));
                }
                Ok(())
            }
            Op::AtomicStore { to, value, order } => {
                self.no_result(inst, "atomicstore")?;
                self.wants(*to, Ty::Ptr, "atomicstore")?;
                self.wants(*value, Ty::I64, "atomicstore")?;
                let to = self.operand(*to)?;
                let value = self.operand(*value)?;
                let _ = writeln!(
                    out,
                    "  store atomic i64 {value}, ptr {to} {}, align 8",
                    order_text(*order)
                );
                barrier_after_store(out, self.layouts.target(), *order);
                Ok(())
            }
            Op::AtomicExchange {
                at,
                expected,
                desired,
                success,
                failure,
                dec,
            } => self.atomic_exchange(
                out,
                inst,
                (*at, *expected, *desired),
                (*success, *failure),
                *dec,
            ),
            Op::AtomicRmw { op, at, by, order } => {
                self.atomic_arith(out, inst, op.text(), *at, *by, *order)
            }
            Op::Fence { order } => {
                self.no_result(inst, "fence")?;
                let _ = writeln!(out, "  fence {}", order_text(*order));
                Ok(())
            }
            Op::Assume { value, facts } => self.assume(out, inst, *value, facts),
            Op::ByteOf { number } => {
                let result = self.one_result(inst)?;
                self.wants(*number, Ty::I8, "byteof")?;
                let number = self.operand(*number)?;
                // No instruction of the machine either way: where a byte is
                // an `i8`, the cast is to the type it has.
                let _ = writeln!(out, "  %v{result} = bitcast i8 {number} to {BYTE}");
                Ok(())
            }
            Op::NumberOf { byte } => {
                let result = self.one_result(inst)?;
                self.wants(*byte, Ty::Byte, "numberof")?;
                let byte = self.operand(*byte)?;
                // A number is said to be defined and a byte is not, so the
                // number is frozen, which is no instruction of the machine.
                if self.dialect.byte_type {
                    let cast = self.names.take();
                    let _ = writeln!(out, "  {cast} = bytecast {BYTE} {byte} to i8");
                    let _ = writeln!(out, "  %v{result} = freeze i8 {cast}");
                } else {
                    let _ = writeln!(out, "  %v{result} = freeze {BYTE} {byte}");
                }
                Ok(())
            }
            Op::Freeze { byte } => {
                let result = self.one_result(inst)?;
                self.wants(*byte, Ty::Byte, "freeze")?;
                let byte = self.operand(*byte)?;
                let _ = writeln!(out, "  %v{result} = freeze {BYTE} {byte}");
                Ok(())
            }
            Op::Address { of } => {
                let result = self.one_result(inst)?;
                self.wants(*of, Ty::Ptr, "address")?;
                let of = self.operand(*of)?;
                // The same number either way; `ptrtoaddr` says that nothing
                // is exposed, where LLVM has it.
                let cast = match self.dialect.ptrtoaddr {
                    true => "ptrtoaddr",
                    false => "ptrtoint",
                };
                let _ = writeln!(out, "  %v{result} = {cast} ptr {of} to i64");
                Ok(())
            }
            Op::Offset { base, by } => {
                let result = self.one_result(inst)?;
                self.wants(*base, Ty::Ptr, "offset")?;
                self.wants(*by, Ty::I64, "offset")?;
                let base = self.operand(*base)?;
                let by = self.operand(*by)?;
                let _ = writeln!(out, "  %v{result} = getelementptr i8, ptr {base}, i64 {by}");
                Ok(())
            }
            Op::Expose { of } => {
                let result = self.one_result(inst)?;
                self.wants(*of, Ty::Ptr, "expose")?;
                let of = self.operand(*of)?;
                let _ = writeln!(out, "  %v{result} = ptrtoint ptr {of} to i64");
                Ok(())
            }
            Op::FromExposed { number } => {
                let result = self.one_result(inst)?;
                self.wants(*number, Ty::I64, "fromexposed")?;
                let number = self.operand(*number)?;
                let _ = writeln!(out, "  %v{result} = inttoptr i64 {number} to ptr");
                Ok(())
            }
            Op::ThreadCreate { handle, entry, arg } => {
                let result = self.one_result(inst)?;
                self.wants(*handle, Ty::Ptr, "threadcreate")?;
                self.wants(*arg, Ty::Ptr, "threadcreate")?;
                let callee = self.program.function(*entry).ok_or_else(|| {
                    self.broken(format!("no function has the id {}", entry.index()))
                })?;
                if !is_name(&callee.name) {
                    return Err(self.broken("a function has a name the text form cannot write"));
                }
                let takes: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
                if takes != [Ty::Ptr] || !callee.results.is_empty() || callee.cycle.is_some() {
                    return Err(self.broken(format!(
                        "a thread runs `{}`, which does not take one ptr and give nothing back",
                        callee.name
                    )));
                }
                self.collected.thread_entries.insert(entry.index());
                self.collected.intrinsics.add(Intrinsic::ThreadCreate);
                let handle = self.operand(*handle)?;
                let arg = self.operand(*arg)?;
                let (given, frozen) = (self.names.take(), self.names.take());
                // The attributes are the default ones, and C calls the entry
                // `@t.NAME`, which calls the function with its convention.
                let _ = writeln!(
                    out,
                    "  {given} = call i32 @pthread_create(ptr {handle}, ptr null, ptr @t.{}, ptr {arg})",
                    callee.name
                );
                let _ = writeln!(out, "  {frozen} = freeze i32 {given}");
                let _ = writeln!(out, "  %v{result} = sext i32 {frozen} to i64");
                Ok(())
            }
            Op::ThreadJoin { thread } => {
                self.no_result(inst, "threadjoin")?;
                self.wants(*thread, Ty::I64, "threadjoin")?;
                self.collected.intrinsics.add(Intrinsic::ThreadJoin);
                let thread = self.operand(*thread)?;
                let given = self.names.take();
                // The handle is of a thread that was made and not joined, so
                // the call does not fail, and what it gives is not read.
                let _ = writeln!(
                    out,
                    "  {given} = call i32 @pthread_join(i64 {thread}, ptr null)"
                );
                Ok(())
            }
            // The entry block made it.
            Op::Slot(_) => self.one_result(inst).map(|_| ()),
            Op::Alloca { of, count } => {
                let result = self.one_result(inst)?;
                self.wants(*count, Ty::I64, "alloca")?;
                if !self.saved {
                    self.saved = true;
                    self.collected.intrinsics.add(Intrinsic::StackSave);
                    let _ = writeln!(
                        out,
                        "  {} = call ptr @llvm.stacksave.p0()",
                        save_name(self.at)
                    );
                }
                let count = self.operand(*count)?;
                let line = stack_array(self.layouts, of, Some(&count), &self.function.name)?;
                let _ = writeln!(out, "  %v{result} = {line}");
                Ok(())
            }
            Op::Call { func, args } => self.call(out, inst, *func, args),
            Op::CallCode {
                code,
                params,
                results,
                args,
            } => self.call_code(out, inst, *code, params, results, args),
            Op::CallSymbol { symbol, args } => {
                self.call_symbol(out, number, inst, *symbol, args, None)
            }
            Op::CallSymbolInto { symbol, args, into } => {
                self.call_symbol(out, number, inst, *symbol, args, Some(*into))
            }
        }
    }

    /// The LLVM type of the integer type an instruction names.
    fn integer(&self, ty: Ty, what: &str) -> Result<&'static str, EmitError> {
        integer_kind(ty)
            .ok_or_else(|| self.broken(format!("`{what}` is on integers, and {ty:?} is none")))
    }

    /// Checks that a variant is two constructors without a field.
    fn decision(&self, dec: VariantId) -> Result<(), EmitError> {
        let def = variant_def(self.program, dec)?;
        if variant_kind(def) != VariantKind::Bit {
            return Err(self.broken(format!(
                "the variant `{}` is not two constructors without a field",
                def.name
            )));
        }
        Ok(())
    }

    /// The names of the tag and of the slot of the option a checked
    /// operation at an integer type gives back: constructor 0 holds one
    /// value of that type and constructor 1 holds nothing.
    fn option_names(
        &self,
        inst: &Inst,
        option: VariantId,
        ty: Ty,
    ) -> Result<(String, String), EmitError> {
        let result = self.one_result_value(inst)?;
        let def = variant_def(self.program, option)?;
        let shaped = def.ctors.len() == 2
            && def.ctor(0).is_some_and(|ctor| ctor.fields == [ty])
            && def.ctor(1).is_some_and(|ctor| ctor.fields.is_empty());
        if !shaped {
            return Err(self.broken(format!(
                "the variant `{}` is not one constructor of {ty:?} and one of nothing",
                def.name
            )));
        }
        let names = self.names_of(result)?;
        let [tag, slot] = names.as_slice() else {
            return Err(self.broken(format!("a value of `{}` is not a tag and a slot", def.name)));
        };
        Ok((tag.clone(), slot.clone()))
    }

    /// One operation on two integers of one width.
    fn int(
        &mut self,
        out: &mut String,
        inst: &Inst,
        op: IntOp,
        ty: Ty,
        a: ValueId,
        b: ValueId,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        let kind = self.integer(ty, "int")?;
        self.wants(a, ty, "int")?;
        self.wants(b, ty, "int")?;
        let (left, right) = (self.operand(a)?, self.operand(b)?);
        // `nuw` and `nsw` are facts a proof gave, so `--no-attributes` drops
        // them.
        let flag = |wrap: Wrap| match wrap {
            Wrap::NotUnsigned if proof_facts_written(self.options) => " nuw",
            Wrap::NotSigned if proof_facts_written(self.options) => " nsw",
            _ => "",
        };
        // The order and the rotations are intrinsics. A rotation is a funnel
        // shift of the operand with itself, which reads its count modulo
        // the width.
        let intrinsic = match op {
            IntOp::MinUnsigned => Some((OnBits::Umin, false)),
            IntOp::MinSigned => Some((OnBits::Smin, false)),
            IntOp::MaxUnsigned => Some((OnBits::Umax, false)),
            IntOp::MaxSigned => Some((OnBits::Smax, false)),
            IntOp::RotateLeft => Some((OnBits::Fshl, true)),
            IntOp::RotateRight => Some((OnBits::Fshr, true)),
            _ => None,
        };
        if let Some((which, twice)) = intrinsic {
            let width = self.width_of(ty, "int")?;
            let operands: &[&str] = match twice {
                true => &[&left, &left, &right],
                false => &[&left, &right],
            };
            let into = format!("%v{result}");
            on_bits(
                out,
                &mut self.collected.intrinsics,
                (which, width),
                operands,
                &into,
            );
            return Ok(());
        }
        let (name, flag) = match op {
            IntOp::Add(wrap) => ("add", flag(wrap)),
            IntOp::Sub(wrap) => ("sub", flag(wrap)),
            IntOp::Mul(wrap) => ("mul", flag(wrap)),
            IntOp::DivUnsigned => ("udiv", ""),
            IntOp::DivSigned => ("sdiv", ""),
            IntOp::RemUnsigned => ("urem", ""),
            IntOp::RemSigned => ("srem", ""),
            IntOp::And => ("and", ""),
            IntOp::Or => ("or", ""),
            IntOp::Xor => ("xor", ""),
            IntOp::ShiftLeft => ("shl", ""),
            IntOp::ShiftRightLogical => ("lshr", ""),
            IntOp::ShiftRightArithmetic => ("ashr", ""),
            IntOp::MinUnsigned
            | IntOp::MinSigned
            | IntOp::MaxUnsigned
            | IntOp::MaxSigned
            | IntOp::RotateLeft
            | IntOp::RotateRight => return Err(self.broken("an intrinsic that was not written")),
        };
        let _ = writeln!(out, "  %v{result} = {name}{flag} {kind} {left}, {right}");
        Ok(())
    }

    /// The intrinsic width of an integer type.
    fn width_of(&self, ty: Ty, what: &str) -> Result<Width, EmitError> {
        ty.bits()
            .and_then(Width::of_bits)
            .ok_or_else(|| self.broken(format!("`{what}` is on integers, and {ty:?} is none")))
    }

    /// The precision of a float type, for the name of an intrinsic.
    fn precision(&self, ty: Ty, what: &str) -> Result<Precision, EmitError> {
        match ty {
            Ty::F32 => Ok(Precision::Single),
            Ty::F64 => Ok(Precision::Double),
            _ => Err(self.broken(format!("`{what}` is on floats, and {ty:?} is none"))),
        }
    }

    /// One instruction on floats (`lang.md` 5). Each is one instruction or
    /// intrinsic of LLVM with no flag, so none reads or changes the
    /// floating-point environment: `bitcast`; `fneg`, `llvm.fabs` and
    /// `llvm.copy_sign`, which change the sign bit alone; `llvm.is.fpclass`
    /// and `fcmp`; `llvm.fptosi.sat` and `llvm.fptoui.sat`, which saturate
    /// and give zero for a NaN where a plain `fptosi` gives poison; and
    /// `sitofp` and `uitofp`, which round to the nearest, ties to even.
    ///
    /// Constructor 0 of a decision is the one the test holds for and its tag
    /// is 0, so a test asks the classes its mask does not name, and a
    /// comparison is turned around into its unordered other side.
    fn float_op(&mut self, out: &mut String, inst: &Inst) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        match &inst.op {
            Op::Bitcast { from, to, a } => {
                self.wants(*a, *from, "bitcast")?;
                let (source, target) = (ty_text(self.program, *from)?, ty_text(self.program, *to)?);
                let operand = self.operand(*a)?;
                let _ = writeln!(out, "  %v{result} = bitcast {source} {operand} to {target}");
            }
            Op::FloatSign { op, ty, a, b } => {
                let precision = self.precision(*ty, "sign")?;
                let kind = precision.text();
                self.wants(*a, *ty, "sign")?;
                let left = self.operand(*a)?;
                let which = match (op, b) {
                    (SignOp::Negate, None) => {
                        let _ = writeln!(out, "  %v{result} = fneg {kind} {left}");
                        return Ok(());
                    }
                    (SignOp::Abs, None) => (FloatSign::Fabs, format!("{kind} {left}")),
                    (SignOp::CopySign, Some(b)) => {
                        self.wants(*b, *ty, "sign")?;
                        let right = self.operand(*b)?;
                        (
                            FloatSign::Copysign,
                            format!("{kind} {left}, {kind} {right}"),
                        )
                    }
                    _ => {
                        return Err(
                            self.broken("a change of the sign of the wrong count of floats")
                        );
                    }
                };
                let intrinsic = Intrinsic::Sign(which.0, precision);
                self.collected.intrinsics.add(intrinsic);
                let _ = writeln!(
                    out,
                    "  %v{result} = call {kind} @{}({})",
                    intrinsic.name(),
                    which.1
                );
            }
            Op::FloatArith { op, ty, a, b, c } => {
                let precision = self.precision(*ty, "farith")?;
                let kind = precision.text();
                let mut operands = Vec::with_capacity(op.operands());
                for operand in std::iter::once(a).chain(b).chain(c) {
                    self.wants(*operand, *ty, "farith")?;
                    operands.push(self.operand(*operand)?);
                }
                if operands.len() != op.operands() {
                    return Err(
                        self.broken("an operation of arithmetic of the wrong count of floats")
                    );
                }
                // No flag: without `contract` or `fast` LLVM fuses no product
                // into a sum and keeps every bit of the result (`lang.md` 5).
                let instruction = match op {
                    FloatArith::Add => Some("fadd"),
                    FloatArith::Sub => Some("fsub"),
                    FloatArith::Mul => Some("fmul"),
                    FloatArith::Div => Some("fdiv"),
                    FloatArith::Sqrt | FloatArith::Fma => None,
                };
                match instruction {
                    Some(instruction) => {
                        let _ = writeln!(
                            out,
                            "  %v{result} = {instruction} {kind} {}, {}",
                            operands[0], operands[1]
                        );
                    }
                    None => {
                        let which = match op {
                            FloatArith::Sqrt => FloatRounded::Sqrt,
                            _ => FloatRounded::Fma,
                        };
                        let intrinsic = Intrinsic::Arith(which, precision);
                        self.collected.intrinsics.add(intrinsic);
                        let written: Vec<String> = operands
                            .iter()
                            .map(|operand| format!("{kind} {operand}"))
                            .collect();
                        let _ = writeln!(
                            out,
                            "  %v{result} = call {kind} @{}({})",
                            intrinsic.name(),
                            written.join(", ")
                        );
                    }
                }
            }
            Op::FloatTest { test, ty, a, dec } => {
                let precision = self.precision(*ty, "ftest")?;
                let kind = precision.text();
                self.decision(*dec)?;
                self.wants(*a, *ty, "ftest")?;
                let operand = self.operand(*a)?;
                match test.class_mask() {
                    Some(mask) => {
                        // Every class but those of the mask: the ten bits of
                        // `llvm.is.fpclass`.
                        let others = !mask & 0x3ff;
                        let intrinsic = Intrinsic::IsFpclass(precision);
                        self.collected.intrinsics.add(intrinsic);
                        let _ = writeln!(
                            out,
                            "  %v{result} = call i1 @{}({kind} {operand}, i32 {others})",
                            intrinsic.name()
                        );
                    }
                    None => {
                        // The sign bit is the top bit of the integer of the
                        // same bits: it is clear where that is not below zero.
                        let bits = ty
                            .float_bits()
                            .and_then(integer_kind)
                            .ok_or_else(|| self.broken("a float with no integer of its bits"))?;
                        let cast = self.names.take();
                        let _ = writeln!(out, "  {cast} = bitcast {kind} {operand} to {bits}");
                        let _ = writeln!(out, "  %v{result} = icmp sge {bits} {cast}, 0");
                    }
                }
            }
            Op::FloatCompare { op, ty, a, b, dec } => {
                let kind = self.precision(*ty, "fcompare")?.text();
                self.decision(*dec)?;
                self.wants(*a, *ty, "fcompare")?;
                self.wants(*b, *ty, "fcompare")?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                // Constructor 0 is the one the comparison holds for, as of
                // the integers.
                let condition = op.negated();
                let _ = writeln!(
                    out,
                    "  %v{result} = fcmp {condition} {kind} {left}, {right}"
                );
            }
            Op::FloatToInt {
                from,
                to,
                signed,
                a,
            } => {
                let precision = self.precision(*from, "fptoint")?;
                let width = self.width_of(*to, "fptoint")?;
                self.wants(*a, *from, "fptoint")?;
                let operand = self.operand(*a)?;
                let sign = match signed {
                    true => Sign::Signed,
                    false => Sign::Unsigned,
                };
                let intrinsic = Intrinsic::FpToIntSat(sign, width, precision);
                self.collected.intrinsics.add(intrinsic);
                let _ = writeln!(
                    out,
                    "  %v{result} = call {} @{}({} {operand})",
                    width.text(),
                    intrinsic.name(),
                    precision.text()
                );
            }
            Op::IntToFloat {
                from,
                signed,
                to,
                a,
            } => {
                let source = self.integer(*from, "inttofp")?;
                let target = self.precision(*to, "inttofp")?.text();
                self.wants(*a, *from, "inttofp")?;
                let operand = self.operand(*a)?;
                let cast = match signed {
                    true => "sitofp",
                    false => "uitofp",
                };
                let _ = writeln!(out, "  %v{result} = {cast} {source} {operand} to {target}");
            }
            Op::FloatConvert { from, to, a } => {
                let source = self.precision(*from, "fpconvert")?;
                let target = self.precision(*to, "fpconvert")?;
                self.wants(*a, *from, "fpconvert")?;
                let operand = self.operand(*a)?;
                // No flag: `fptrunc` rounds to the nearest, ties to even, in
                // the default environment, and `fpext` changes no value.
                let cast = match (*from, *to) {
                    (Ty::F32, Ty::F64) => "fpext",
                    (Ty::F64, Ty::F32) => "fptrunc",
                    _ => return Err(self.broken("a conversion of a float to its own type")),
                };
                let _ = writeln!(
                    out,
                    "  %v{result} = {cast} {} {operand} to {}",
                    source.text(),
                    target.text()
                );
            }
            _ => return Err(self.broken("an instruction on floats that is none")),
        }
        Ok(())
    }

    /// One instruction on vectors (`lang.md` 5). Each is one instruction or
    /// intrinsic of LLVM on the vector type `<n x iW>`, with no flag:
    /// `extractelement` and `insertelement`; `shufflevector` of two operands
    /// at the constant mask of the indices of a key; `add`, `truncated_difference`, `mul`, `and`,
    /// `or`, `xor`, `shl`, `lshr` and `ashr`, whose counts a proof keeps
    /// below the width, so none is poison; `llvm.umin` and its like, and a
    /// rotation as `llvm.fshl` or `llvm.fshr` of the operand with itself;
    /// `llvm.ctpop`, `llvm.ctlz` and `llvm.cttz` with `false`, so a lane of
    /// zero gives the width, `llvm.swap_bytes` and `llvm.reverse_bits`; and
    /// `llvm.vector.reduce.add` and its like.
    ///
    /// Three are two instructions of LLVM, written together. A splat is
    /// `insertelement` into `poison` and a `shufflevector` of lane 0 to every
    /// lane, the form LLVM's own builder writes for one (`CreateVectorSplat`),
    /// which the code generator matches as a broadcast: `dup` on arm64,
    /// `vpbroadcast` with AVX2. A comparison is an `icmp`, which gives
    /// `<n x i1>`, and a `sext` of that to the lane width, which the code
    /// generator folds into the compare of the target, since that gives the
    /// mask itself: `cmeq` and `cmhi`, `pcmpeq` and `pcmpgt`. A `select` reads
    /// the top bit of each lane of the mask as an `icmp slt` against zero,
    /// which the code generator folds into a blend that reads that bit where
    /// the target has one, `pblendvb` and `blendvps` from SSE4.1, and into a
    /// test of the sign and a bitwise select where it has none, `cmlt` and
    /// `bsl` on arm64.
    fn vector_op(&mut self, out: &mut String, inst: &Inst) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        let into = format!("%v{result}");
        let ty = match &inst.op {
            Op::Splat { ty, .. }
            | Op::Extract { ty, .. }
            | Op::Insert { ty, .. }
            | Op::VectorInt { ty, .. }
            | Op::VectorUnary { ty, .. }
            | Op::VectorCompare { ty, .. }
            | Op::VectorSelect { ty, .. }
            | Op::Shuffle { ty, .. }
            | Op::VectorReduce { ty, .. } => *ty,
            _ => return Err(self.broken("an instruction on vectors that is none")),
        };
        let kind = vector_kind(ty);
        let lane = self.integer(ty.lane(), "a vector")?;
        let width = self.width_of(ty.lane(), "a vector")?;
        let count = ty.count();
        let whole = Ty::Vector(ty);
        match &inst.op {
            Op::Splat { a, .. } => {
                self.wants(*a, ty.lane(), "splat")?;
                let operand = self.operand(*a)?;
                let first = self.names.take();
                let _ = writeln!(
                    out,
                    "  {first} = insertelement {kind} poison, {lane} {operand}, i64 0"
                );
                let _ = writeln!(
                    out,
                    "  {into} = shufflevector {kind} {first}, {kind} poison, <{count} x i32> zeroinitializer"
                );
            }
            Op::Extract { v, index, .. } => {
                self.wants(*v, whole, "extract")?;
                self.wants(*index, Ty::I64, "extract")?;
                let (vector, at) = (self.operand(*v)?, self.operand(*index)?);
                let _ = writeln!(out, "  {into} = extractelement {kind} {vector}, i64 {at}");
            }
            Op::Insert { v, index, a, .. } => {
                self.wants(*v, whole, "insert")?;
                self.wants(*index, Ty::I64, "insert")?;
                self.wants(*a, ty.lane(), "insert")?;
                let (vector, at) = (self.operand(*v)?, self.operand(*index)?);
                let operand = self.operand(*a)?;
                let _ = writeln!(
                    out,
                    "  {into} = insertelement {kind} {vector}, {lane} {operand}, i64 {at}"
                );
            }
            Op::VectorInt { op, a, b, .. } => {
                self.wants(*a, whole, "int")?;
                self.wants(*b, whole, "int")?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                let (name, intrinsic) = match op {
                    IntOp::Add(Wrap::May) => ("add", None),
                    IntOp::Sub(Wrap::May) => ("sub", None),
                    IntOp::Mul(Wrap::May) => ("mul", None),
                    IntOp::And => ("and", None),
                    IntOp::Or => ("or", None),
                    IntOp::Xor => ("xor", None),
                    IntOp::ShiftLeft => ("shl", None),
                    IntOp::ShiftRightLogical => ("lshr", None),
                    IntOp::ShiftRightArithmetic => ("ashr", None),
                    IntOp::MinUnsigned => ("", Some((OnBits::Umin, false))),
                    IntOp::MinSigned => ("", Some((OnBits::Smin, false))),
                    IntOp::MaxUnsigned => ("", Some((OnBits::Umax, false))),
                    IntOp::MaxSigned => ("", Some((OnBits::Smax, false))),
                    IntOp::RotateLeft => ("", Some((OnBits::Fshl, true))),
                    IntOp::RotateRight => ("", Some((OnBits::Fshr, true))),
                    other => {
                        return Err(self.broken(format!(
                            "`int {}` does not act on the lanes of a vector",
                            other.text()
                        )));
                    }
                };
                match intrinsic {
                    Some((which, twice)) => {
                        let operands: &[&str] = match twice {
                            true => &[&left, &left, &right],
                            false => &[&left, &right],
                        };
                        on_lanes(
                            out,
                            &mut self.collected.intrinsics,
                            (which, width, count),
                            operands,
                            &into,
                        );
                    }
                    None => {
                        let _ = writeln!(out, "  {into} = {name} {kind} {left}, {right}");
                    }
                }
            }
            Op::VectorUnary { op, a, .. } => {
                self.wants(*a, whole, "unary")?;
                let operand = self.operand(*a)?;
                let which = match op {
                    UnaryOp::Not => {
                        let _ = writeln!(out, "  {into} = xor {kind} {operand}, splat ({lane} -1)");
                        return Ok(());
                    }
                    // LLVM has `swap_bytes` of whole pairs of bytes only, and the
                    // bytes of one byte are that byte.
                    UnaryOp::SwapBytes if ty.lane() == Ty::I8 => {
                        let _ = writeln!(out, "  {into} = bitcast {kind} {operand} to {kind}");
                        return Ok(());
                    }
                    UnaryOp::Popcount => OnBits::Ctpop,
                    UnaryOp::LeadingZeros => OnBits::Ctlz,
                    UnaryOp::TrailingZeros => OnBits::Cttz,
                    UnaryOp::SwapBytes => OnBits::Bswap,
                    UnaryOp::ReverseBits => OnBits::Bitreverse,
                };
                on_lanes(
                    out,
                    &mut self.collected.intrinsics,
                    (which, width, count),
                    &[&operand],
                    &into,
                );
            }
            Op::VectorCompare { op, a, b, .. } => {
                self.wants(*a, whole, "compare")?;
                self.wants(*b, whole, "compare")?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                let condition = op.text();
                let holds = self.names.take();
                let _ = writeln!(out, "  {holds} = icmp {condition} {kind} {left}, {right}");
                let _ = writeln!(out, "  {into} = sext <{count} x i1> {holds} to {kind}");
            }
            Op::VectorSelect { mask, a, b, .. } => {
                self.wants(*mask, whole, "select")?;
                self.wants(*a, whole, "select")?;
                self.wants(*b, whole, "select")?;
                let mask = self.operand(*mask)?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                let top = self.names.take();
                let _ = writeln!(out, "  {top} = icmp slt {kind} {mask}, zeroinitializer");
                let _ = writeln!(
                    out,
                    "  {into} = select <{count} x i1> {top}, {kind} {left}, {kind} {right}"
                );
            }
            Op::Shuffle {
                out: to,
                a,
                b,
                mask,
                ..
            } => {
                self.wants(*a, whole, "shuffle")?;
                self.wants(*b, whole, "shuffle")?;
                let (left, right) = (self.operand(*a)?, self.operand(*b)?);
                let indices: Vec<String> =
                    mask.iter().map(|index| format!("i32 {index}")).collect();
                let _ = writeln!(
                    out,
                    "  {into} = shufflevector {kind} {left}, {kind} {right}, <{} x i32> <{}>",
                    to.count(),
                    indices.join(", ")
                );
            }
            Op::VectorReduce { op, a, .. } => {
                self.wants(*a, whole, "reduce")?;
                let operand = self.operand(*a)?;
                let intrinsic = Intrinsic::Reduce(*op, width, count);
                self.collected.intrinsics.add(intrinsic);
                let _ = writeln!(
                    out,
                    "  {into} = call {lane} @{}({kind} {operand})",
                    intrinsic.name()
                );
            }
            _ => return Err(self.broken("an instruction on vectors that is none")),
        }
        Ok(())
    }

    /// One operation on one integer. Flipping every bit is an `xor` with
    /// all ones, and the bytes of one byte are that byte: LLVM has `swap_bytes`
    /// of whole pairs of bytes only.
    fn int_unary(
        &mut self,
        out: &mut String,
        inst: &Inst,
        op: UnaryOp,
        ty: Ty,
        a: ValueId,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        let kind = self.integer(ty, "unary")?;
        self.wants(a, ty, "unary")?;
        let operand = self.operand(a)?;
        let which = match op {
            UnaryOp::Not => {
                let _ = writeln!(out, "  %v{result} = xor {kind} {operand}, -1");
                return Ok(());
            }
            UnaryOp::SwapBytes if ty == Ty::I8 => {
                let _ = writeln!(out, "  %v{result} = bitcast {kind} {operand} to {kind}");
                return Ok(());
            }
            UnaryOp::Popcount => OnBits::Ctpop,
            UnaryOp::LeadingZeros => OnBits::Ctlz,
            UnaryOp::TrailingZeros => OnBits::Cttz,
            UnaryOp::SwapBytes => OnBits::Bswap,
            UnaryOp::ReverseBits => OnBits::Bitreverse,
        };
        let width = self.width_of(ty, "unary")?;
        let into = format!("%v{result}");
        on_bits(
            out,
            &mut self.collected.intrinsics,
            (which, width),
            &[&operand],
            &into,
        );
        Ok(())
    }

    /// One operation on unsigned integers of one width that gives two
    /// words. The whole product is a multiply at twice the width, which
    /// LLVM has inside a function and never across a call. A sum with a
    /// carry is two adds with their overflow bits, whose carry in is a bit:
    /// the shape the code generator makes one add with carry of.
    fn int_wide(
        &mut self,
        out: &mut String,
        inst: &Inst,
        (op, ty): (WideOp, Ty),
        (a, b, carry): (ValueId, ValueId, Option<ValueId>),
    ) -> Result<(), EmitError> {
        let [low, high] = inst.results.as_slice() else {
            return Err(self.broken(format!(
                "this wide defines two values and {} are named",
                inst.results.len()
            )));
        };
        let (low, high) = (format!("%v{}", low.index()), format!("%v{}", high.index()));
        let kind = self.integer(ty, "wide")?;
        let width = self.width_of(ty, "wide")?;
        let bits = ty.bits().unwrap_or(64);
        self.wants(a, ty, "wide")?;
        self.wants(b, ty, "wide")?;
        let (left, right) = (self.operand(a)?, self.operand(b)?);
        let checked = match op {
            WideOp::MulWide => {
                let double = format!("i{}", 2 * bits);
                let (x, y, product, upper) = (
                    self.names.take(),
                    self.names.take(),
                    self.names.take(),
                    self.names.take(),
                );
                let _ = writeln!(out, "  {x} = zext {kind} {left} to {double}");
                let _ = writeln!(out, "  {y} = zext {kind} {right} to {double}");
                let _ = writeln!(out, "  {product} = mul nuw {double} {x}, {y}");
                let _ = writeln!(out, "  {low} = trunc {double} {product} to {kind}");
                let _ = writeln!(out, "  {upper} = lshr {double} {product}, {bits}");
                let _ = writeln!(out, "  {high} = trunc {double} {upper} to {kind}");
                return Ok(());
            }
            WideOp::AddCarry => Checked::Add,
            WideOp::SubBorrow => Checked::Sub,
        };
        let Some(carry) = carry else {
            return Err(self.broken("a wide that carries has no carry"));
        };
        self.wants(carry, ty, "wide")?;
        let carry = self.operand(carry)?;
        // The carry is 0 or 1, as a proof says: its low bit is all of it.
        let (bit, word, first, out_bit) = (
            self.names.take(),
            self.names.take(),
            self.names.take(),
            self.names.take(),
        );
        let (first_wrapped, second_wrapped) = (self.names.take(), self.names.take());
        let _ = writeln!(out, "  {bit} = trunc {kind} {carry} to i1");
        let _ = writeln!(out, "  {word} = zext i1 {bit} to {kind}");
        let intrinsic = Intrinsic::Overflow(checked, Sign::Unsigned, width);
        let used = &mut self.collected.intrinsics;
        checked_overflow(
            out,
            &mut self.names,
            used,
            intrinsic,
            (&left, &right),
            (&first, &first_wrapped),
        );
        checked_overflow(
            out,
            &mut self.names,
            used,
            intrinsic,
            (&first, &word),
            (&low, &second_wrapped),
        );
        // Of the two steps one at most wraps.
        let _ = writeln!(out, "  {out_bit} = or i1 {first_wrapped}, {second_wrapped}");
        let _ = writeln!(out, "  {high} = zext i1 {out_bit} to {kind}");
        Ok(())
    }

    /// One checked operation on two integers of one width. Whether the
    /// operation has a result is the tag of the option it gives back and the
    /// result is its one slot, so there is no branch. A divide and a shift
    /// run on operands that have a result whatever the program gave: where
    /// the divisor or the count is refused, another stands in for it, and
    /// the tag says that the slot is not read.
    fn int_checked(
        &mut self,
        out: &mut String,
        inst: &Inst,
        (op, signed, ty): (CheckedOp, bool, Ty),
        (a, b): (ValueId, ValueId),
        option: VariantId,
    ) -> Result<(), EmitError> {
        let kind = self.integer(ty, "checked")?;
        self.wants(a, ty, "checked")?;
        self.wants(b, ty, "checked")?;
        let (word, slot) = self.option_names(inst, option, ty)?;
        // The bit that says the operation has no result. The tag is that bit
        // as a word, written where each path below ends.
        let tag = self.names.take();
        let (left, right) = (self.operand(a)?, self.operand(b)?);
        let arith = match op {
            CheckedOp::Add => Some(Checked::Add),
            CheckedOp::Sub => Some(Checked::Sub),
            CheckedOp::Mul => Some(Checked::Mul),
            _ => None,
        };
        if let Some(which) = arith {
            let sign = if signed { Sign::Signed } else { Sign::Unsigned };
            let width = ty
                .bits()
                .and_then(Width::of_bits)
                .ok_or_else(|| self.broken("a checked operation at no width"))?;
            checked_overflow(
                out,
                &mut self.names,
                &mut self.collected.intrinsics,
                Intrinsic::Overflow(which, sign, width),
                (&left, &right),
                (&slot, &tag),
            );
            widen_tag(out, &tag, &word);
            return Ok(());
        }
        let bits = ty.bits().unwrap_or(64);
        if matches!(op, CheckedOp::ShiftLeft | CheckedOp::ShiftRight) {
            // The count is read unsigned: one below zero is past the width.
            let safe = self.names.take();
            let _ = writeln!(out, "  {tag} = icmp uge {kind} {right}, {bits}");
            let _ = writeln!(out, "  {safe} = select i1 {tag}, {kind} 0, {kind} {right}");
            let name = match (op, signed) {
                (CheckedOp::ShiftLeft, _) => "shl",
                (_, true) => "ashr",
                (_, false) => "lshr",
            };
            let _ = writeln!(out, "  {slot} = {name} {kind} {left}, {safe}");
            widen_tag(out, &tag, &word);
            return Ok(());
        }
        let zero = self.names.take();
        let _ = writeln!(out, "  {zero} = icmp eq {kind} {right}, 0");
        if signed {
            // The lowest value divided by -1 is the one quotient that does
            // not fit.
            let (lowest, _) = range(ty, true);
            let (low, minus, both) = (self.names.take(), self.names.take(), self.names.take());
            let _ = writeln!(out, "  {low} = icmp eq {kind} {left}, {lowest}");
            let _ = writeln!(out, "  {minus} = icmp eq {kind} {right}, -1");
            let _ = writeln!(out, "  {both} = and i1 {low}, {minus}");
            let _ = writeln!(out, "  {tag} = or i1 {zero}, {both}");
        } else {
            let _ = writeln!(out, "  {tag} = or i1 {zero}, false");
        }
        let safe = self.names.take();
        let _ = writeln!(out, "  {safe} = select i1 {tag}, {kind} 1, {kind} {right}");
        let name = match (op, signed) {
            (CheckedOp::Div, true) => "sdiv",
            (CheckedOp::Div, false) => "udiv",
            (_, true) => "srem",
            (_, false) => "urem",
        };
        let _ = writeln!(out, "  {slot} = {name} {kind} {left}, {safe}");
        widen_tag(out, &tag, &word);
        Ok(())
    }

    /// The instruction that gives the bits of an integer at another width,
    /// without the name it is bound to.
    fn conversion(
        &self,
        from: Ty,
        signed: bool,
        to: Ty,
        operand: &str,
    ) -> Result<String, EmitError> {
        let (source, target) = (self.integer(from, "convert")?, self.integer(to, "convert")?);
        let cast = match (from.bits(), to.bits()) {
            (Some(narrow), Some(wide)) if narrow < wide => match signed {
                true => "sext",
                false => "zext",
            },
            (Some(wide), Some(narrow)) if narrow < wide => "trunc",
            // The same bits: no instruction of the machine.
            _ => "bitcast",
        };
        Ok(format!("{cast} {source} {operand} to {target}"))
    }

    /// The number an integer is at another type, when that type has it: the
    /// bits at the other width, and whether the number is outside what the
    /// two types share, read by the sign of the source.
    fn convert_checked(
        &mut self,
        out: &mut String,
        inst: &Inst,
        (from, from_signed): (Ty, bool),
        (to, to_signed): (Ty, bool),
        a: ValueId,
        option: VariantId,
    ) -> Result<(), EmitError> {
        let kind = self.integer(from, "convert checked")?;
        self.wants(a, from, "convert checked")?;
        let (word, slot) = self.option_names(inst, option, to)?;
        let tag = self.names.take();
        let operand = self.operand(a)?;
        let (source_low, source_high) = range(from, from_signed);
        let (target_low, target_high) = range(to, to_signed);
        let (below, above) = match from_signed {
            true => ("slt", "sgt"),
            false => ("ult", "ugt"),
        };
        let mut outside: Vec<String> = Vec::new();
        if target_low > source_low {
            let test = self.names.take();
            let _ = writeln!(
                out,
                "  {test} = icmp {below} {kind} {operand}, {target_low}"
            );
            outside.push(test);
        }
        if target_high < source_high {
            let test = self.names.take();
            let _ = writeln!(
                out,
                "  {test} = icmp {above} {kind} {operand}, {target_high}"
            );
            outside.push(test);
        }
        let first = outside.first().map_or("false", String::as_str);
        let second = outside.get(1).map_or("false", String::as_str);
        let _ = writeln!(out, "  {tag} = or i1 {first}, {second}");
        widen_tag(out, &tag, &word);
        let line = self.conversion(from, from_signed, to, &operand)?;
        let _ = writeln!(out, "  {slot} = {line}");
        Ok(())
    }

    /// One compare and exchange. LLVM gives the value found and whether it
    /// exchanged; constructor 0 is the one it exchanged for and its value is
    /// 0, so the bit is turned around. The strong form is the one written: it
    /// exchanges whenever the value is the one expected (`lang.md` 5).
    fn atomic_exchange(
        &mut self,
        out: &mut String,
        inst: &Inst,
        (at, expected, desired): (ValueId, ValueId, ValueId),
        (success, failure): (Order, Order),
        dec: VariantId,
    ) -> Result<(), EmitError> {
        let [found, exchanged] = inst.results.as_slice() else {
            return Err(self.broken(format!(
                "this atomicexchange defines two values and {} are named",
                inst.results.len()
            )));
        };
        let def = variant_def(self.program, dec)?;
        if variant_kind(def) != VariantKind::Bit {
            return Err(self.broken(format!(
                "the variant `{}` is not two constructors without a field",
                def.name
            )));
        }
        self.wants(at, Ty::Ptr, "atomicexchange")?;
        self.wants(expected, Ty::I64, "atomicexchange")?;
        self.wants(desired, Ty::I64, "atomicexchange")?;
        let (at, expected, desired) = (
            self.operand(at)?,
            self.operand(expected)?,
            self.operand(desired)?,
        );
        let (found, exchanged) = (found.index(), exchanged.index());
        let pair = self.names.take();
        let bit = self.names.take();
        // The value found is read at one order or the other.
        barrier_before_read(out, self.layouts.target(), failure);
        let _ = writeln!(
            out,
            "  {pair} = cmpxchg ptr {at}, i64 {expected}, i64 {desired} {} {}, align 8",
            order_text(success),
            order_text(failure)
        );
        let _ = writeln!(out, "  %v{found} = extractvalue {{ i64, i1 }} {pair}, 0");
        let _ = writeln!(out, "  {bit} = extractvalue {{ i64, i1 }} {pair}, 1");
        let _ = writeln!(out, "  %v{exchanged} = xor i1 {bit}, true");
        // The value found was read at one order or the other.
        if !success.acquires() || !failure.acquires() {
            branch_on_read(out, self.layouts.target(), &format!("%v{found}"));
        }
        // The store is the half that exchanged, at the order of success.
        barrier_after_store(out, self.layouts.target(), success);
        Ok(())
    }

    /// An add or a subtract in place, which gives the value that was there.
    fn atomic_arith(
        &mut self,
        out: &mut String,
        inst: &Inst,
        kind: &str,
        at: ValueId,
        by: ValueId,
        order: Order,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        self.wants(at, Ty::Ptr, "atomicrmw")?;
        self.wants(by, Ty::I64, "atomicrmw")?;
        let at = self.operand(at)?;
        let by = self.operand(by)?;
        barrier_before_read(out, self.layouts.target(), order);
        let _ = writeln!(
            out,
            "  %v{result} = atomicrmw {kind} ptr {at}, i64 {by} {}, align 8",
            order_text(order)
        );
        if !order.acquires() {
            branch_on_read(out, self.layouts.target(), &format!("%v{result}"));
        }
        barrier_after_store(out, self.layouts.target(), order);
        Ok(())
    }

    /// An `equal` of two addresses. Constructor 0 is the one the comparison
    /// holds for and its value is 0, so the condition is turned around.
    /// `negated` is the predicate that holds where the comparison does not:
    /// constructor 0 is the one it holds for, and its value is 0.
    fn equal(
        &mut self,
        out: &mut String,
        inst: &Inst,
        (a, b, dec): (ValueId, ValueId, VariantId),
        negated: &str,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        self.decision(dec)?;
        self.wants(a, Ty::Ptr, "equal")?;
        self.wants(b, Ty::Ptr, "equal")?;
        let left = self.operand(a)?;
        let right = self.operand(b)?;
        let _ = writeln!(out, "  %v{result} = icmp {negated} ptr {left}, {right}");
        Ok(())
    }

    /// Reads one value from memory. A variant with fields splits the block: the
    /// tag decides which constructor is read, and the slots meet in a join.
    fn load(
        &mut self,
        out: &mut String,
        number: usize,
        inst: &Inst,
        from: ValueId,
        ty: Ty,
        (volatile, unaligned): (bool, bool),
    ) -> Result<(), EmitError> {
        let result = self.one_result_value(inst)?;
        self.wants(from, Ty::Ptr, "load")?;
        if self.ty_of(result)? != ty {
            return Err(self.broken(format!(
                "this load gives v{} another type than it reads",
                result.index()
            )));
        }
        let base = self.operand(from)?;
        let into = self.names_of(result)?;
        let path = format!("b{}.i{number}", self.at);
        let here = self.here.clone();
        let mut mem = Mem::new(self.program, self.layouts, &mut self.names)
            .volatile(volatile)
            .unaligned(unaligned);
        let end = mem.load(
            out,
            Step {
                path: &path,
                here: &here,
            },
            At {
                base: &base,
                offset: 0,
            },
            ty,
            &into,
        )?;
        self.here = end;
        Ok(())
    }

    /// Writes one value to memory.
    fn store(
        &mut self,
        out: &mut String,
        number: usize,
        inst: &Inst,
        (to, value): (ValueId, ValueId),
        (volatile, unaligned): (bool, bool),
    ) -> Result<(), EmitError> {
        if !inst.results.is_empty() {
            return Err(self.broken(format!(
                "this store defines {} values and a store defines none",
                inst.results.len()
            )));
        }
        self.wants(to, Ty::Ptr, "store")?;
        let ty = self.ty_of(value)?;
        let base = self.operand(to)?;
        let values = self.operands(value)?;
        let path = format!("b{}.i{number}", self.at);
        let here = self.here.clone();
        let mut mem = Mem::new(self.program, self.layouts, &mut self.names)
            .volatile(volatile)
            .unaligned(unaligned);
        let end = mem.store(
            out,
            Step {
                path: &path,
                here: &here,
            },
            At {
                base: &base,
                offset: 0,
            },
            ty,
            &values,
        )?;
        self.here = end;
        Ok(())
    }

    /// A call of a function of the program, with that function's convention:
    /// the convention follows the callee, from inside its cycle or from
    /// outside.
    fn call(
        &mut self,
        out: &mut String,
        inst: &Inst,
        func: FuncId,
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        let callee = self
            .program
            .function(func)
            .ok_or_else(|| self.broken(format!("no function has the id {}", func.index())))?;
        if !is_name(&callee.name) {
            return Err(self.broken("a function has a name the text form cannot write"));
        }
        let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
        self.check_args("this call", args, &params)?;
        let results = callee.results.clone();
        let head = format!("call {}", convention(callee));
        let target = format!("@f.{}", callee.name);
        if returns_through_memory(self.program, callee)? {
            return self.call_through_memory(out, inst, &head, &target, args, &results);
        }
        let call = CallText {
            head,
            ret: results_text(self.program, &results)?,
            shape: String::new(),
            extension: "",
            noundef: results_defined(self.program, &results)?,
            target,
            args: self.argument_list(args)?,
        };
        self.bind(out, inst, &call, &results)
    }

    /// A call of a function that writes its results to an address. The address
    /// is an `alloca` of this function's entry block, one for each call site,
    /// and each scalar is read back out of it. The `alloca` of a caller is
    /// never handed to a `musttail`, which would leave it behind.
    fn call_through_memory(
        &mut self,
        out: &mut String,
        inst: &Inst,
        head: &str,
        target: &str,
        args: &[ValueId],
        results: &[Ty],
    ) -> Result<(), EmitError> {
        if inst.results.len() != results.len() {
            return Err(self.broken(format!(
                "this call gives back {} values and {} are named",
                results.len(),
                inst.results.len()
            )));
        }
        let Some(first) = inst.results.first() else {
            return Err(self.broken("this call gives back nothing through memory"));
        };
        let Some(landing) = self.landings.get(&first.index()) else {
            return Err(self.broken(format!(
                "the call that gives v{} has no place to put its results",
                first.index()
            )));
        };
        let address = landing.address.clone();
        let whole = landing.whole.clone();
        let rest = self.argument_list(args)?;
        let separator = if rest.is_empty() { "" } else { ", " };
        let _ = writeln!(
            out,
            "  {head} void {target}(ptr noundef {address}{separator}{rest})"
        );
        let kinds = result_types(self.program, results)?;
        let names = self.result_names(&inst.results)?;
        for (slot, (name, kind)) in names.iter().zip(&kinds).enumerate() {
            let field = self.names.take();
            let _ = writeln!(
                out,
                "  {field} = getelementptr inbounds {whole}, ptr {address}, i32 0, i32 {slot}"
            );
            let align = align_of(self.layouts.target(), kind);
            let _ = writeln!(out, "  {name} = load {kind}, ptr {field}, align {align}");
        }
        Ok(())
    }

    /// A call through a code address. The verifier refuses the address of a
    /// function of a cycle, so the convention here is always `fastcc`.
    fn call_code(
        &mut self,
        out: &mut String,
        inst: &Inst,
        code: ValueId,
        params: &[Ty],
        results: &[Ty],
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        if self.ty_of(code)? != Ty::Code {
            return Err(self.broken(format!(
                "the value v{} this callcode goes through is not a code address",
                code.index()
            )));
        }
        self.check_args("this callcode", args, params)?;
        let call = CallText {
            head: "call fastcc".to_string(),
            ret: results_text(self.program, results)?,
            shape: String::new(),
            extension: "",
            noundef: results_defined(self.program, results)?,
            target: self.operand(code)?,
            args: self.argument_list(args)?,
        };
        self.bind(out, inst, &call, results)
    }

    /// A call of a C function, in the C ABI of the target ([`crate::abi`]).
    ///
    /// An `int` argument is truncated and an `int` result sign extended, which
    /// is what makes the `i64` of the RIR; a variant with no field crosses as
    /// a word, so an `i1` is extended on the way out and truncated on the way
    /// in.
    ///
    /// A struct, and a variant with fields, cross one way and one way only:
    /// the leaves are written into a block of memory the entry block made, and
    /// then its words are loaded and handed over, or its address is. A result
    /// comes back the same way round.
    ///
    /// Every value read back from C is frozen. C is outside what the checker
    /// proved, so a `noundef` on it would be a claim and not a fact; `freeze`
    /// costs no instruction and makes the value defined whatever C gave, which
    /// is what keeps the `noundef` on the program's own parameters true. A
    /// word that goes OUT is frozen too: a variant writes the payload of the
    /// live constructor and leaves the rest of the block as it found it.
    fn call_symbol(
        &mut self,
        out: &mut String,
        number: usize,
        inst: &Inst,
        symbol: SymbolId,
        args: &[CArg],
        into: Option<ValueId>,
    ) -> Result<(), EmitError> {
        let which = self.symbols_written;
        self.symbols_written = which.saturating_add(1);
        let program = self.program;
        let found = program
            .symbol(symbol)
            .ok_or_else(|| self.broken(format!("no symbol has the id {}", symbol.index())))?;
        if !is_name(&found.name) {
            return Err(self.broken("a C symbol has a name the text form cannot write"));
        }
        no_code_across_c(program, found)?;
        let fits = match found.variadic {
            true => args.len() >= found.params.len(),
            false => args.len() == found.params.len(),
        };
        if !fits {
            return Err(self.broken(format!(
                "the symbol `{}` takes {} arguments and this call has {}",
                found.name,
                found.params.len(),
                args.len()
            )));
        }
        let (args, tail) = args.split_at(found.params.len());
        let target = self.layouts.target();
        let crossings = symbol_crossings(program, self.layouts, found)?;
        let opens = symbol_splits(program, self.layouts, found);
        let Some(places) = self.places.get(which).cloned() else {
            return Err(self.broken("this call of a C function has no place for its structs"));
        };
        let path = format!("b{}.i{number}", self.at);
        let mut list =
            self.c_argument_list(out, &path, &found.params, &crossings, &places, args)?;
        // What a call passes after `...` is a word, an integer of 32 bits
        // or more or a double, of the type of its operand: LLVM's backend
        // puts it where the target passes the arguments of `...`, and on
        // x86-64 sets `%al` from the type of the call (`lang.md` 5).
        for arg in tail {
            let CArg::Leaf(value) = arg else {
                return Err(self.broken("an argument after `...` is a struct"));
            };
            let ty = self.ty_of(*value)?;
            let more = self.direct_argument(out, CType::Leaf(ty), *value)?;
            list = if list.is_empty() {
                more
            } else {
                format!("{list}, {more}")
            };
        }
        self.collected.symbols.insert(symbol.index());

        // Where the result goes, and what the call therefore gives back.
        let mut ret = "void".to_string();
        let mut back = Back::None;
        if let Some(ctype) = found.result {
            match (crossings.abi.result, &crossings.result) {
                (Some(Pass::Direct), _) => {
                    ret = ctype_text(program, ctype)?.to_string();
                    back = Back::Direct(ctype);
                }
                (Some(Pass::Memory { size }), Some(crossing)) => {
                    let Some(place) = places.result.clone() else {
                        return Err(self.broken("this call has no place for its result"));
                    };
                    // The address the result is written to is the first
                    // argument of the call.
                    let first = format!("{} {place}", sret_parameter(size, crossing.align));
                    list = if list.is_empty() {
                        first
                    } else {
                        format!("{first}, {list}")
                    };
                    back = Back::Block(place);
                }
                (Some(pass), Some(crossing)) => {
                    let Some(place) = places.result.clone() else {
                        return Err(self.broken("this call has no place for its result"));
                    };
                    let Some(whole) = struct_result(target, pass, crossing) else {
                        return Err(self.broken("this call gives back a struct of no LLVM type"));
                    };
                    ret = whole.clone();
                    let words = result_words(target, crossing);
                    let offsets = (0..words.len())
                        .map(|index| word_offset(crossing, index))
                        .collect();
                    back = Back::Words {
                        words,
                        offsets,
                        whole,
                        place,
                    };
                }
                _ => {}
            }
        }

        let extension = match back {
            Back::Direct(ctype) => ctype_extension(ctype),
            _ => "",
        };
        let shape = match found.variadic {
            true => {
                let mut types = Vec::new();
                for ctype in &found.params {
                    types.push(ctype_text(program, *ctype)?);
                }
                types.push("...");
                format!(" ({})", types.join(", "))
            }
            false => String::new(),
        };
        let call = CallText {
            head: "call".to_string(),
            ret,
            shape,
            extension,
            noundef: false,
            target: format!("@{}", found.name),
            args: list,
        };
        self.write_call(out, inst, &call, &back)?;
        match into {
            // The struct is in the block the call took it back in, and goes
            // where the program asked for it.
            Some(into) => {
                let (Back::Words { place, .. } | Back::Block(place)) = &back else {
                    return Err(self.broken("this call writes a result that crosses on its own"));
                };
                let size = crossings.result.as_ref().map_or(0, |found| found.size);
                let into = self.operand(into)?;
                self.copy_bytes(out, &into, place, size);
            }
            None => self.read_result(out, &path, inst, &crossings, &back)?,
        }
        if opens {
            // The call is one instruction of its block, so what comes after it
            // stands in one label whatever the moves inside it opened. `ends`
            // works the same label out without writing anything.
            let join = format!("{path}.join");
            let _ = writeln!(out, "  br label %{join}");
            let _ = writeln!(out, "{join}:");
            self.here = join;
        }
        Ok(())
    }

    /// Writes the call itself and binds what comes back in registers.
    fn write_call(
        &mut self,
        out: &mut String,
        inst: &Inst,
        call: &CallText,
        back: &Back,
    ) -> Result<(), EmitError> {
        match back {
            Back::None => self.bind(out, inst, call, &[]),
            // The leaves are read out of the block of memory afterwards.
            Back::Block(_) => {
                let _ = writeln!(out, "  {}", call.text());
                Ok(())
            }
            Back::Direct(ctype) => {
                let result = self.one_result(inst)?;
                let given = self.names.take();
                let _ = writeln!(out, "  {given} = {}", call.text());
                let text = call.ret.clone();
                if *ctype == CType::Int {
                    let frozen = self.names.take();
                    let _ = writeln!(out, "  {frozen} = freeze i32 {given}");
                    let _ = writeln!(out, "  %v{result} = sext i32 {frozen} to i64");
                } else if ctype_is_a_bit(self.program, *ctype)? {
                    let frozen = self.names.take();
                    let _ = writeln!(out, "  {frozen} = freeze {text} {given}");
                    let _ = writeln!(out, "  %v{result} = trunc {text} {frozen} to i1");
                } else if *ctype == CType::Leaf(Ty::Byte) {
                    // C gave a number, and a byte that is a number is that
                    // number: no instruction of the machine.
                    let frozen = self.names.take();
                    let _ = writeln!(out, "  {frozen} = freeze {text} {given}");
                    let _ = writeln!(out, "  %v{result} = bitcast {text} {frozen} to {BYTE}");
                } else {
                    let _ = writeln!(out, "  %v{result} = freeze {text} {given}");
                }
                Ok(())
            }
            Back::Words {
                words,
                offsets,
                whole,
                place,
            } => {
                let (words, whole, place) = (words.clone(), whole.clone(), place.clone());
                let offsets = offsets.clone();
                let given = self.names.take();
                let _ = writeln!(out, "  {given} = {}", call.text());
                for (index, word) in words.iter().enumerate() {
                    let piece = if words.len() == 1 {
                        given.clone()
                    } else {
                        let piece = self.names.take();
                        let _ = writeln!(out, "  {piece} = extractvalue {whole} {given}, {index}");
                        piece
                    };
                    let frozen = self.names.take();
                    let _ = writeln!(out, "  {frozen} = freeze {} {piece}", word.text());
                    let at = offsets.get(index).copied().unwrap_or(0);
                    let address = self.word_address(out, &place, at);
                    let _ = writeln!(
                        out,
                        "  store {} {frozen}, ptr {address}, align {BLOCK_ALIGN}",
                        word.text()
                    );
                }
                Ok(())
            }
        }
    }

    /// Reads the leaves of a struct result out of the block of memory it came
    /// back in. Every scalar is frozen: C wrote those bytes.
    fn read_result(
        &mut self,
        out: &mut String,
        path: &str,
        inst: &Inst,
        crossings: &Crossings,
        back: &Back,
    ) -> Result<(), EmitError> {
        let (Back::Words { place, .. } | Back::Block(place)) = back else {
            return Ok(());
        };
        let place = place.clone();
        let leaves = match &crossings.result {
            Some(crossing) => crossing.leaves.clone(),
            None => Vec::new(),
        };
        if inst.results.len() != leaves.len() {
            return Err(self.broken(format!(
                "this call gives back {} leaves and {} are named",
                leaves.len(),
                inst.results.len()
            )));
        }
        for (index, (value, leaf)) in inst.results.iter().zip(&leaves).enumerate() {
            if self.ty_of(*value)? != leaf.ty {
                return Err(self.broken(format!(
                    "the value v{} is not the type the leaf {index} of this result is",
                    value.index()
                )));
            }
            let into = self.names_of(*value)?;
            let below = format!("{path}.r{index}");
            self.move_out(out, &below, &place, leaf.offset, leaf.ty, &into)?;
        }
        Ok(())
    }

    /// Writes a call and binds what it gives back: nothing, one scalar, or a
    /// literal struct that `extractvalue` takes apart.
    fn bind(
        &mut self,
        out: &mut String,
        inst: &Inst,
        call: &CallText,
        results: &[Ty],
    ) -> Result<(), EmitError> {
        if inst.results.len() != results.len() {
            return Err(self.broken(format!(
                "this call gives back {} values and {} are named",
                results.len(),
                inst.results.len()
            )));
        }
        let names = self.result_names(&inst.results)?;
        match names.as_slice() {
            [] => {
                let _ = writeln!(out, "  {}", call.text());
            }
            [only] => {
                let _ = writeln!(out, "  {only} = {}", call.text());
            }
            many => {
                let temporary = self.names.take();
                let _ = writeln!(out, "  {temporary} = {}", call.text());
                for (slot, name) in many.iter().enumerate() {
                    let _ = writeln!(
                        out,
                        "  {name} = extractvalue {} {temporary}, {slot}",
                        call.ret
                    );
                }
            }
        }
        Ok(())
    }

    /// How a block ends.
    fn end(&mut self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        match &block.end {
            End::Jump { to, args } => {
                let target = self.block_number(*to)?;
                if target == 0 {
                    return Err(self.broken("the entry block b0 is jumped to"));
                }
                let params = self.block_params(*to)?;
                // The arguments are written in the `phi`s of the block they go
                // to; here they are only checked.
                self.check_args(&format!("the jump to b{target}"), args, &params)?;
                self.restore(out, index, target as usize);
                let _ = writeln!(out, "  br label %b{target}");
                Ok(())
            }
            End::Switch { on, arms } => self.switch(out, index, *on, arms),
            End::Return(values) => self.ret(out, values),
            End::TailCall { func, args } => self.tail_call(out, *func, args),
            End::Unreachable => {
                self.unreachable(out);
                Ok(())
            }
        }
    }

    /// A `switch` on a variant. A variant of two constructors and no field is
    /// an `i1` and a `br`; any other is an `i64` and a `switch`. An arm whose
    /// constructor holds fields goes through an edge block of its own, which
    /// carries them.
    /// A constructor a proof ruled out has no arm and goes to a block that
    /// cannot be reached.
    fn switch(
        &mut self,
        out: &mut String,
        index: usize,
        on: ValueId,
        arms: &[(u32, BlockId)],
    ) -> Result<(), EmitError> {
        let Ty::Variant(id) = self.ty_of(on)? else {
            return Err(self.broken(format!(
                "the switch is on v{}, which is not a variant",
                on.index()
            )));
        };
        let def = variant_def(self.program, id)?;
        let slots = slots_of(self.program, id)?;
        let niche = slots.niche();
        let mut targets: Vec<Option<u32>> = vec![None; def.ctors.len()];
        for (ctor, block) in arms {
            let number = self.block_number(*block)?;
            let name = def.name.clone();
            let Some(slot) = targets.get_mut(*ctor as usize) else {
                return Err(self.broken(format!("the variant `{name}` has no constructor {ctor}")));
            };
            if slot.is_some() {
                return Err(self.broken(format!(
                    "the switch names the constructor {ctor} of `{name}` twice"
                )));
            }
            *slot = Some(number);
        }
        // Where each constructor goes: its block, its edge block when it holds
        // fields, or the block that cannot be reached.
        let missing = format!("b{index}.missing");
        let mut needed = false;
        let mut labels: Vec<String> = Vec::with_capacity(targets.len());
        // The edge blocks to write after the end: the constructor and the block
        // its arm goes on to.
        let mut arm_blocks: Vec<(u32, u32)> = Vec::new();
        for (number, target) in targets.iter().enumerate() {
            let ctor = u32::try_from(number).unwrap_or(u32::MAX);
            let holds = def.ctor(ctor).is_some_and(|ctor| !ctor.fields.is_empty());
            // An arm that restores the stack does it in an edge block of its
            // own, which the other arms do not pass through.
            let restores = target.is_some_and(|block| self.restores(index, block as usize));
            match target {
                None => {
                    needed = true;
                    labels.push(missing.clone());
                }
                Some(block) if holds || restores => {
                    arm_blocks.push((ctor, *block));
                    labels.push(arm_label(index, ctor));
                }
                Some(block) => labels.push(format!("b{block}")),
            }
        }
        let value = self.operand_at(on, 0)?;
        if let Some(full) = niche {
            // Null is the constructor that holds nothing, and the other one
            // holds the address itself.
            let empty = 1 - full.min(1);
            let test = self.names.take();
            let _ = writeln!(out, "  {test} = icmp eq ptr {value}, null");
            let pick = |ctor: u32| {
                labels
                    .get(ctor as usize)
                    .cloned()
                    .unwrap_or_else(|| missing.clone())
            };
            let _ = writeln!(
                out,
                "  br i1 {test}, label %{}, label %{}",
                pick(empty),
                pick(full)
            );
        } else if slots.tag() == "i1" {
            let on_true = labels.get(1).cloned().unwrap_or_else(|| missing.clone());
            let on_false = labels.first().cloned().unwrap_or_else(|| missing.clone());
            let _ = writeln!(out, "  br i1 {value}, label %{on_true}, label %{on_false}");
        } else {
            // LLVM wants a default even when every constructor has an arm.
            needed = true;
            let _ = writeln!(out, "  switch i64 {value}, label %{missing} [");
            for (number, label) in labels.iter().enumerate() {
                if *label != missing {
                    let _ = writeln!(out, "    i64 {number}, label %{label}");
                }
            }
            out.push_str("  ]\n");
        }
        for (ctor, block) in arm_blocks {
            let _ = writeln!(out, "{}:", arm_label(index, ctor));
            self.restore(out, index, block as usize);
            let _ = writeln!(out, "  br label %b{block}");
        }
        if needed {
            let _ = writeln!(out, "{missing}:");
            self.unreachable(out);
        }
        Ok(())
    }

    /// Leaves the function. One scalar is returned bare, several are built into
    /// a literal struct, and none is `void`. A function that writes its results
    /// to an address stores each scalar there and gives back nothing.
    fn ret(&mut self, out: &mut String, values: &[ValueId]) -> Result<(), EmitError> {
        let program = self.program;
        let results = self.function.results.as_slice();
        self.check_args("this return", values, results)?;
        let whole = results_text(program, results)?;
        let mut scalars: Vec<(&'static str, String)> = Vec::new();
        for value in values {
            scalars.extend(self.typed(*value)?);
        }
        if self.through_memory {
            for (slot, (kind, operand)) in scalars.iter().enumerate() {
                let field = self.names.take();
                let _ = writeln!(
                    out,
                    "  {field} = getelementptr inbounds {whole}, ptr {RESULT_ADDRESS}, i32 0, i32 {slot}"
                );
                let align = align_of(self.layouts.target(), kind);
                let _ = writeln!(out, "  store {kind} {operand}, ptr {field}, align {align}");
            }
            out.push_str("  ret void\n");
            return Ok(());
        }
        match scalars.as_slice() {
            [] => {
                out.push_str("  ret void\n");
            }
            [(kind, operand)] => {
                let _ = writeln!(out, "  ret {kind} {operand}");
            }
            many => {
                let mut held = "poison".to_string();
                for (slot, (kind, operand)) in many.iter().enumerate() {
                    let temporary = self.names.take();
                    let _ = writeln!(
                        out,
                        "  {temporary} = insertvalue {whole} {held}, {kind} {operand}, {slot}"
                    );
                    held = temporary;
                }
                let _ = writeln!(out, "  ret {whole} {held}");
            }
        }
        Ok(())
    }

    /// A call in tail position inside one recursion cycle. `musttail` is what
    /// makes it a jump and not a hope, and it needs `tailcc` on both sides.
    fn tail_call(
        &mut self,
        out: &mut String,
        func: FuncId,
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        let function = self.function;
        let callee = self
            .program
            .function(func)
            .ok_or_else(|| self.broken(format!("no function has the id {}", func.index())))?;
        if !is_name(&callee.name) {
            return Err(self.broken("a function has a name the text form cannot write"));
        }
        if function.cycle.is_none() || function.cycle != callee.cycle {
            return Err(self.broken(format!(
                "this tailcall goes to `{}`, and both have to be in one cycle",
                callee.name
            )));
        }
        if callee.results != function.results {
            return Err(self.broken(format!(
                "this tailcall goes to `{}`, which does not give back what this function does",
                callee.name
            )));
        }
        let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
        self.check_args("this tailcall", args, &params)?;
        // The callee has this function's results, so it made the same choice:
        // it takes the address this one was given and writes there.
        if self.through_memory {
            let rest = self.argument_list(args)?;
            let separator = if rest.is_empty() { "" } else { ", " };
            let _ = writeln!(
                out,
                "  musttail call tailcc void @f.{}(ptr noundef {RESULT_ADDRESS}{separator}{rest})",
                callee.name
            );
            out.push_str("  ret void\n");
            return Ok(());
        }
        let call = CallText {
            head: "musttail call tailcc".to_string(),
            ret: results_text(self.program, &callee.results)?,
            shape: String::new(),
            extension: "",
            noundef: results_defined(self.program, &callee.results)?,
            target: format!("@f.{}", callee.name),
            args: self.argument_list(args)?,
        };
        if call.ret == "void" {
            let _ = writeln!(out, "  {}", call.text());
            out.push_str("  ret void\n");
        } else {
            let temporary = self.names.take();
            let _ = writeln!(out, "  {temporary} = {}", call.text());
            let _ = writeln!(out, "  ret {} {temporary}", call.ret);
        }
        Ok(())
    }

    /// The block whose saved stack pointer an edge from one block to another
    /// restores, when it restores one: the outermost block that makes an
    /// array on the stack, dominates where the edge leaves, and does not
    /// strictly dominate where it goes. Those blocks all dominate the one the
    /// edge leaves, so they are a chain, and restoring the outermost frees
    /// every array of the chain.
    fn restore_of(&self, from: usize, to: usize) -> Option<usize> {
        let mut found: Option<usize> = None;
        for &block in &self.saves {
            let leaves =
                self.dom.dominates(block, from) && (block == to || !self.dom.dominates(block, to));
            if !leaves {
                continue;
            }
            found = match found {
                Some(outer) if self.dom.dominates(outer, block) => Some(outer),
                _ => Some(block),
            };
        }
        found
    }

    /// True when the edge from one block to another restores the stack.
    fn restores(&self, from: usize, to: usize) -> bool {
        self.restore_of(from, to).is_some()
    }

    /// Restores the stack pointer on the edge from one block to another, when
    /// that edge leaves an array on the stack behind.
    fn restore(&mut self, out: &mut String, from: usize, to: usize) {
        if let Some(block) = self.restore_of(from, to) {
            self.collected.intrinsics.add(Intrinsic::StackRestore);
            let _ = writeln!(
                out,
                "  call void @llvm.stackrestore.p0(ptr {})",
                save_name(block)
            );
        }
    }

    /// A place a proof says control never gets to. Without the proof the
    /// program stops there instead of walking into what LLVM may do.
    fn unreachable(&mut self, out: &mut String) {
        if !proof_facts_written(self.options) {
            self.collected.intrinsics.add(Intrinsic::Trap);
            out.push_str("  call void @llvm.trap()\n");
        }
        out.push_str("  unreachable\n");
    }

    /// The arguments of a call of a function of the program: every scalar of
    /// every value, in order.
    fn argument_list(&self, args: &[ValueId]) -> Result<String, EmitError> {
        let mut out = String::new();
        let mut written = 0;
        for value in args {
            for (kind, operand, attribute) in self.typed_defined(*value)? {
                if written > 0 {
                    out.push_str(", ");
                }
                written += 1;
                let _ = write!(out, "{kind}{attribute} {operand}");
            }
        }
        Ok(out)
    }

    /// The arguments of a call of a C function, and the lines that make them.
    ///
    /// An `i64` that crosses as C's `int` is truncated first, and a variant of
    /// two constructors is extended to a word; both are a line of their own. A
    /// struct is written into its block of memory and then handed over as the
    /// words of that block, or as its address.
    fn c_argument_list(
        &mut self,
        out: &mut String,
        path: &str,
        params: &[CType],
        crossings: &Crossings,
        places: &Places,
        args: &[CArg],
    ) -> Result<String, EmitError> {
        let target = self.layouts.target();
        let mut list: Vec<String> = Vec::with_capacity(args.len());
        for (index, (arg, ctype)) in args.iter().zip(params).enumerate() {
            let (Some(pass), Some(crossing)) = (
                crossings.abi.params.get(index).copied(),
                crossings.params.get(index),
            ) else {
                return Err(self.broken(format!(
                    "the argument {index} of this callsymbol has no C type"
                )));
            };
            if pass == Pass::Direct {
                let CArg::Leaf(value) = arg else {
                    return Err(self.broken(format!(
                        "the argument {index} of this callsymbol is a struct and its parameter is not"
                    )));
                };
                list.push(self.direct_argument(out, *ctype, *value)?);
                continue;
            }
            let Some(place) = places.args.get(&index).cloned() else {
                return Err(self.broken(format!(
                    "the argument {index} of this callsymbol has no block of memory"
                )));
            };
            match arg {
                // C gets a copy of the block, in the block the call hands
                // over: the size of the struct and its alignment are the
                // call's, whatever the block of the program is.
                CArg::Block(block) => {
                    let block = self.operand(*block)?;
                    self.copy_bytes(out, &place, &block, crossing.size);
                }
                CArg::Leaf(_) | CArg::Struct(..) => {
                    self.write_struct(out, path, index, crossing, arg, &place)?;
                }
            }
            list.extend(self.hand_over(out, target, pass, crossing, &place)?);
        }
        Ok(list.join(", "))
    }

    /// One argument that crosses on its own: a leaf, a variant with no field,
    /// or C's `int`.
    fn direct_argument(
        &mut self,
        out: &mut String,
        ctype: CType,
        value: ValueId,
    ) -> Result<String, EmitError> {
        let ty = ctype_text(self.program, ctype)?;
        let operand = self.operand(value)?;
        if ctype == CType::Int {
            let temporary = self.names.take();
            let _ = writeln!(out, "  {temporary} = trunc i64 {operand} to i32");
            return Ok(format!("i32 noundef {temporary}"));
        }
        if ctype_is_a_bit(self.program, ctype)? {
            let temporary = self.names.take();
            let _ = writeln!(out, "  {temporary} = zext i1 {operand} to {ty}");
            return Ok(format!("{ty} noundef {temporary}"));
        }
        let parameter = direct_parameter(self.program, ctype)?;
        if ctype == CType::Leaf(Ty::Byte) {
            // C takes an `unsigned char`, a number, so the byte is turned
            // into the number it is, as `numberof` turns it.
            let number = self.names.take();
            if self.dialect.byte_type {
                let cast = self.names.take();
                let _ = writeln!(out, "  {cast} = bytecast {BYTE} {operand} to {ty}");
                let _ = writeln!(out, "  {number} = freeze {ty} {cast}");
            } else {
                let _ = writeln!(out, "  {number} = freeze {BYTE} {operand}");
            }
            return Ok(format!("{parameter} {number}"));
        }
        Ok(format!("{parameter} {operand}"))
    }

    /// Writes the leaves of one struct argument into its block of memory, each
    /// at the offset `layout.rs` gives it. A leaf that is a variant goes in by
    /// the same `Operation::Store` that writes a variant in memory (`llvm::memory`),
    /// which is the layout C reads.
    fn write_struct(
        &mut self,
        out: &mut String,
        path: &str,
        index: usize,
        crossing: &Crossing,
        arg: &CArg,
        place: &str,
    ) -> Result<(), EmitError> {
        let values: Vec<ValueId> = match arg {
            CArg::Leaf(value) => vec![*value],
            CArg::Struct(_, leaves) => leaves.clone(),
            CArg::Block(_) => {
                return Err(self.broken(format!(
                    "the argument {index} of this callsymbol is a block, which has no leaves"
                )));
            }
        };
        if values.len() != crossing.leaves.len() {
            return Err(self.broken(format!(
                "the argument {index} of this callsymbol is {} leaves and its C type is {}",
                values.len(),
                crossing.leaves.len()
            )));
        }
        for (number, (value, leaf)) in values.iter().zip(&crossing.leaves).enumerate() {
            if self.ty_of(*value)? != leaf.ty {
                return Err(self.broken(format!(
                    "the value v{} is not the type the leaf {number} of the argument {index} is",
                    value.index()
                )));
            }
            let scalars = self.operands(*value)?;
            let below = format!("{path}.a{index}.l{number}");
            self.move_in(out, &below, place, leaf.offset, leaf.ty, &scalars)?;
        }
        Ok(())
    }

    /// Hands a struct over: its address when it crosses through memory, and
    /// the words of its block when it crosses in registers.
    fn hand_over(
        &mut self,
        out: &mut String,
        target: Target,
        pass: Pass,
        crossing: &Crossing,
        place: &str,
    ) -> Result<Vec<String>, EmitError> {
        let texts = struct_parameters(target, pass, crossing);
        let short = || EmitError::Broken("a struct crosses as no argument at all".to_string());
        if matches!(pass, Pass::Memory { .. }) {
            let head = texts.first().cloned().ok_or_else(short)?;
            return Ok(vec![format!("{head} {place}")]);
        }
        let words = parameter_words(target, crossing);
        let mut loaded = Vec::with_capacity(words.len());
        for (index, word) in words.iter().enumerate() {
            let address = self.word_address(out, place, word_offset(crossing, index));
            let raw = self.names.take();
            let _ = writeln!(
                out,
                "  {raw} = load {}, ptr {address}, align {BLOCK_ALIGN}",
                word.text()
            );
            let frozen = self.names.take();
            let _ = writeln!(out, "  {frozen} = freeze {} {raw}", word.text());
            loaded.push(frozen);
        }
        if words_stay_whole(target) {
            let kind = whole_type(crossing, &words);
            let value = if let [only] = loaded.as_slice()
                && !crossing.homogeneous
            {
                only.clone()
            } else {
                let mut held = "poison".to_string();
                for (index, (word, name)) in words.iter().zip(&loaded).enumerate() {
                    let temporary = self.names.take();
                    let _ = writeln!(
                        out,
                        "  {temporary} = insertvalue {kind} {held}, {} {name}, {index}",
                        word.text()
                    );
                    held = temporary;
                }
                held
            };
            let head = texts.first().cloned().ok_or_else(short)?;
            return Ok(vec![format!("{head} {value}")]);
        }
        let mut found = Vec::with_capacity(loaded.len());
        for (text, value) in texts.iter().zip(&loaded) {
            found.push(format!("{text} {value}"));
        }
        if found.len() != loaded.len() {
            return Err(short());
        }
        Ok(found)
    }

    /// `size` bytes from the block at `from` to the one at `to`, either of
    /// which may be one the call hands over or takes back. Only those are
    /// known to be aligned, so the copy says nothing of the alignment.
    fn copy_bytes(&mut self, out: &mut String, to: &str, from: &str, size: u64) {
        self.collected.intrinsics.add(Intrinsic::Memcpy);
        let _ = writeln!(
            out,
            "  call void @{}(ptr align 1 {to}, ptr align 1 {from}, i64 {size}, i1 false)",
            Intrinsic::Memcpy.name()
        );
    }

    /// The address of one word of a block of memory.
    fn word_address(&mut self, out: &mut String, base: &str, offset: u64) -> String {
        if offset == 0 {
            return base.to_string();
        }
        let name = self.names.take();
        // No `inbounds` here: this is a step inside one block the emitter made,
        // not a path a proof gave.
        out.push_str(&field_addr(&name, base, offset, false));
        name
    }

    /// Writes one value of the RIR into a block of memory a struct crosses in.
    fn move_in(
        &mut self,
        out: &mut String,
        path: &str,
        base: &str,
        offset: u64,
        ty: Ty,
        values: &[String],
    ) -> Result<(), EmitError> {
        let here = self.here.clone();
        let loose = self.off_its_alignment(ty, offset);
        let mut mem = Mem::new(self.program, self.layouts, &mut self.names).unaligned(loose);
        let end = mem.store(
            out,
            Step { path, here: &here },
            At { base, offset },
            ty,
            values,
        )?;
        self.here = end;
        Ok(())
    }

    /// Reads one value of the RIR back out of such a block and freezes every
    /// scalar of it: what C wrote there is outside what the checker proved.
    fn move_out(
        &mut self,
        out: &mut String,
        path: &str,
        base: &str,
        offset: u64,
        ty: Ty,
        into: &[String],
    ) -> Result<(), EmitError> {
        let kinds = scalar_types(self.program, ty)?;
        if kinds.len() != into.len() {
            return Err(self.broken(format!(
                "a leaf of a result is {} scalars and {} names are ready",
                kinds.len(),
                into.len()
            )));
        }
        let mut temporaries = Vec::with_capacity(kinds.len());
        for _ in &kinds {
            temporaries.push(self.names.take());
        }
        let here = self.here.clone();
        let loose = self.off_its_alignment(ty, offset);
        let mut mem = Mem::new(self.program, self.layouts, &mut self.names).unaligned(loose);
        let end = mem.load(
            out,
            Step { path, here: &here },
            At { base, offset },
            ty,
            &temporaries,
        )?;
        self.here = end;
        for ((name, kind), temporary) in into.iter().zip(&kinds).zip(&temporaries) {
            let _ = writeln!(out, "  {name} = freeze {kind} {temporary}");
        }
        Ok(())
    }

    /// True when a leaf sits in the block of memory a struct crosses in at
    /// an offset its alignment does not divide, as a field at alignment 1
    /// may: the block is aligned, so the offset says it all.
    fn off_its_alignment(&self, ty: Ty, offset: u64) -> bool {
        self.layouts
            .of_ty(ty)
            .is_some_and(|found| found.align > 1 && !offset.is_multiple_of(found.align))
    }

    /// Checks that a list of values is the list of types it has to be.
    fn check_args(&self, what: &str, args: &[ValueId], params: &[Ty]) -> Result<(), EmitError> {
        if args.len() != params.len() {
            return Err(self.broken(format!(
                "{what} takes {} values and has {}",
                params.len(),
                args.len()
            )));
        }
        for (index, (value, ty)) in args.iter().zip(params).enumerate() {
            if self.ty_of(*value)? != *ty {
                return Err(self.broken(format!(
                    "the value v{} is not the type {what} takes at {index}",
                    value.index()
                )));
            }
        }
        Ok(())
    }

    /// Checks that a value has the type an op needs. LLVM writes the type of
    /// an operand, so an op on the wrong one would write IR that says one
    /// thing and means another.
    fn wants(&self, value: ValueId, ty: Ty, what: &str) -> Result<(), EmitError> {
        let found = self.ty_of(value)?;
        if found != ty {
            return Err(self.broken(format!(
                "the value v{} is {found:?}, and `{what}` takes {ty:?}",
                value.index()
            )));
        }
        Ok(())
    }

    /// Says that an instruction that defines nothing names no value.
    fn no_result(&self, inst: &Inst, what: &str) -> Result<(), EmitError> {
        if inst.results.is_empty() {
            return Ok(());
        }
        Err(self.broken(format!(
            "this {what} defines {} values and it defines none",
            inst.results.len()
        )))
    }

    /// The number of the one value an instruction defines.
    fn one_result(&self, inst: &Inst) -> Result<u32, EmitError> {
        Ok(self.one_result_value(inst)?.index())
    }

    /// The one value an instruction defines.
    fn one_result_value(&self, inst: &Inst) -> Result<ValueId, EmitError> {
        match inst.results.as_slice() {
            [only] => Ok(*only),
            other => Err(self.broken(format!(
                "this instruction defines one value and {} are named",
                other.len()
            ))),
        }
    }

    /// The type of a value.
    fn ty_of(&self, value: ValueId) -> Result<Ty, EmitError> {
        match self.types.get(&value.index()) {
            Some(ty) => Ok(*ty),
            None => Err(self.broken(format!("the value v{} has no definition", value.index()))),
        }
    }

    /// The names a value of this function is bound to, one for each of its
    /// scalars. A value an instruction does not define has none.
    fn names_of(&self, value: ValueId) -> Result<Vec<String>, EmitError> {
        let ty = self.ty_of(value)?;
        Ok(names_for(value, scalars_of(self.program, ty)?))
    }

    /// The names a whole list of results is bound to, in order.
    fn result_names(&self, values: &[ValueId]) -> Result<Vec<String>, EmitError> {
        let mut found = Vec::with_capacity(values.len());
        for value in values {
            found.extend(self.names_of(*value)?);
        }
        Ok(found)
    }

    /// What LLVM calls a value: the names it is bound to, or the text of the
    /// constant it is.
    fn operands(&self, value: ValueId) -> Result<Vec<String>, EmitError> {
        match self.constants.get(&value.index()) {
            Some(found) => {
                // A constant is checked against its type here, so that a wrong
                // one cannot reach the text.
                let want = scalars_of(self.program, self.ty_of(value)?)?;
                if found.len() != want {
                    return Err(self.broken(format!(
                        "the value v{} is {want} scalars and {} are ready",
                        value.index(),
                        found.len()
                    )));
                }
                Ok(found.clone())
            }
            None => self.names_of(value),
        }
    }

    /// The one operand of a value of one scalar.
    fn operand(&self, value: ValueId) -> Result<String, EmitError> {
        match self.operands(value)?.as_slice() {
            [only] => Ok(only.clone()),
            many => Err(self.broken(format!(
                "the value v{} is {} scalars and one is wanted here",
                value.index(),
                many.len()
            ))),
        }
    }

    /// One scalar of a value.
    fn operand_at(&self, value: ValueId, index: usize) -> Result<String, EmitError> {
        let found = self.operands(value)?;
        match found.get(index) {
            Some(only) => Ok(only.clone()),
            None => Err(self.broken(format!(
                "the value v{} has no scalar {index}",
                value.index()
            ))),
        }
    }

    /// The LLVM type and the operand of each scalar of a value.
    fn typed(&self, value: ValueId) -> Result<Vec<(&'static str, String)>, EmitError> {
        let kinds = scalar_types(self.program, self.ty_of(value)?)?;
        let operands = self.operands(value)?;
        if kinds.len() != operands.len() {
            return Err(self.broken(format!(
                "the value v{} is {} scalars and {} operands",
                value.index(),
                kinds.len(),
                operands.len()
            )));
        }
        Ok(kinds.into_iter().zip(operands).collect())
    }

    /// The same, with the attribute each scalar is passed with: ` noundef`
    /// where it is always defined, and nothing for a byte or for a slot of a
    /// variant that some constructor leaves alone (`lang.md` 5).
    fn typed_defined(
        &self,
        value: ValueId,
    ) -> Result<Vec<(&'static str, String, &'static str)>, EmitError> {
        let defined_ones = scalars_defined(self.program, self.ty_of(value)?)?;
        Ok(self
            .typed(value)?
            .into_iter()
            .zip(defined_ones)
            .map(|((kind, operand), always)| {
                (kind, operand, if always { defined(kind) } else { "" })
            })
            .collect())
    }

    /// The number of a block of this function.
    fn block_number(&self, block: BlockId) -> Result<u32, EmitError> {
        if self.function.block(block).is_none() {
            return Err(self.broken(format!("no block has the number {}", block.index())));
        }
        Ok(block.index())
    }

    /// The types a block takes.
    fn block_params(&self, block: BlockId) -> Result<Vec<Ty>, EmitError> {
        let found = self
            .function
            .block(block)
            .ok_or_else(|| self.broken(format!("no block has the number {}", block.index())))?;
        Ok(found.params.iter().map(|(_, ty)| *ty).collect())
    }

    /// The label the end of one block stands in.
    fn end_label(&self, block: usize) -> Result<String, EmitError> {
        match self.ends.get(block) {
            Some(found) => Ok(found.clone()),
            None => Err(self.broken(format!("no block has the number {block}"))),
        }
    }

    /// Says where something the emitter cannot make sense of is.
    fn broken(&self, what: impl Into<String>) -> EmitError {
        EmitError::Broken(format!(
            "in the function `{}`, block b{}: {}",
            self.function.name,
            self.at,
            what.into()
        ))
    }
}

/// The name of the stack pointer a block saves before its first `alloca`.
fn save_name(block: usize) -> String {
    format!("%stack.b{block}")
}

/// An `alloca` of a place, as bytes with the alignment of what it holds: one
/// of it for a `slot`, `count` of it for an array on the stack.
fn stack_array(
    layouts: &Layouts,
    lay: &Lay,
    count: Option<&str>,
    function: &str,
) -> Result<String, EmitError> {
    let found = layouts.of_lay(lay).ok_or_else(|| {
        EmitError::Broken(format!(
            "in `{function}`: a place on the stack is of nothing the program has"
        ))
    })?;
    let many = match count {
        Some(count) => format!(", i64 {count}"),
        None => String::new(),
    };
    Ok(format!(
        "alloca [{} x i8]{many}, align {}",
        found.size, found.align
    ))
}

/// The names a value is bound to: `%vN` when it is one scalar, `%vN.0` and the
/// rest when it is several.
fn names_for(value: ValueId, count: usize) -> Vec<String> {
    let number = value.index();
    if count == 1 {
        return vec![format!("%v{number}")];
    }
    (0..count)
        .map(|slot| format!("%v{number}.{slot}"))
        .collect()
}

/// Where each call of this function that gives its results back through
/// memory puts them, with the `alloca` line the entry block makes for it. The
/// names are taken before anything is written, because an `alloca` stands in
/// the entry block and the call it belongs to stands anywhere.
fn landings(
    program: &Program,
    function: &Function,
    names: &mut Names,
    allocas: &mut Vec<String>,
) -> Result<BTreeMap<u32, Landing>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut found = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            let Op::Call { func, .. } = &inst.op else {
                continue;
            };
            let callee = program
                .function(*func)
                .ok_or_else(|| broken(format!("no function has the id {}", func.index())))?;
            if !returns_through_memory(program, callee)? {
                continue;
            }
            let Some(first) = inst.results.first() else {
                return Err(broken(format!(
                    "the call of `{}` gives back {} values and none is named",
                    callee.name,
                    callee.results.len()
                )));
            };
            let whole = results_text(program, &callee.results)?;
            let address = names.take();
            allocas.push(format!("  {address} = alloca {whole}"));
            found.insert(first.index(), Landing { address, whole });
        }
    }
    Ok(found)
}

/// The blocks of memory every call of a C function in this function hands a
/// struct over in, in the order the calls stand in the function, with the
/// `alloca` line the entry block makes for each.
///
/// A symbol this cannot read gets an empty entry: the call itself says what is
/// wrong with it, where the message can name the block it stands in.
fn places(
    program: &Program,
    layouts: &Layouts,
    function: &Function,
    names: &mut Names,
    allocas: &mut Vec<String>,
) -> Vec<Places> {
    let mut found = Vec::new();
    for block in &function.blocks {
        for inst in &block.insts {
            let (Op::CallSymbol { symbol, .. } | Op::CallSymbolInto { symbol, .. }) = &inst.op
            else {
                continue;
            };
            let crossings = program
                .symbol(*symbol)
                .and_then(|def| symbol_crossings(program, layouts, def).ok());
            let Some(crossings) = crossings else {
                found.push(Places::default());
                continue;
            };
            let mut place = Places::default();
            for (number, (pass, crossing)) in crossings
                .abi
                .params
                .iter()
                .zip(&crossings.params)
                .enumerate()
            {
                if *pass != Pass::Direct {
                    place
                        .args
                        .insert(number, block_of_memory(crossing.size, names, allocas));
                }
            }
            if let (Some(pass), Some(crossing)) = (crossings.abi.result, &crossings.result)
                && pass != Pass::Direct
            {
                place.result = Some(block_of_memory(crossing.size, names, allocas));
            }
            found.push(place);
        }
    }
    found
}

/// The alignment of a block of memory a struct crosses in, and so of each of
/// its words, which stand eight bytes apart. The `byval` and `sret` of the C
/// ABI both want 8, which is what a block of words has anyway.
pub(crate) const BLOCK_ALIGN: u64 = 8;

/// One `alloca` of the entry block for a struct that crosses to C, and its
/// name.
fn block_of_memory(size: u64, names: &mut Names, allocas: &mut Vec<String>) -> String {
    let address = names.take();
    allocas.push(format!(
        "  {address} = alloca {}, align {BLOCK_ALIGN}",
        block_type(size)
    ));
    address
}

/// True when handing a struct to a C function, or taking one back, opens
/// blocks of its own: a variant with fields that is not flat moves with a
/// branch, so what comes after such a call stands in another block.
///
/// `ends` and the call itself both read this, and they have to agree: the call
/// closes with a jump to its own join exactly when this is true.
fn symbol_splits(program: &Program, layouts: &Layouts, symbol: &Symbol) -> bool {
    let Ok(found) = symbol_crossings(program, layouts, symbol) else {
        // A symbol the emitter cannot read opens nothing: the call that names
        // it says what is wrong with it.
        return false;
    };
    let every = found.params.iter().chain(found.result.iter());
    every
        .flat_map(|crossing| crossing.leaves.iter())
        .any(|leaf| {
            // A leaf that crosses on its own has no block of memory at all, and a
            // `Crossing` of one holds no leaf.
            splits(program, layouts, leaf.ty)
        })
}

/// What a value that writes no instruction comes out as.
enum Constant {
    /// Its operands are known.
    Fixed(Vec<String>),
    /// A `make`: its operands follow from the operands of its fields.
    Make {
        variant: VariantId,
        ctor: u32,
        fields: Vec<ValueId>,
    },
}

/// The operands of every value of a function that writes no instruction. LLVM
/// has no instruction that moves a constant, and a `make` is only its fields in
/// their slots, so each one is an operand instead.
fn constants(
    program: &Program,
    layouts: &Layouts,
    types: &BTreeMap<u32, Ty>,
    function: &Function,
) -> Result<BTreeMap<u32, Vec<String>>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut found: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    let mut makes: BTreeMap<u32, (VariantId, u32, Vec<ValueId>)> = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            let text = match &inst.op {
                Op::ConstI64(word) => Constant::Fixed(vec![word.to_string()]),
                // The bits of a constant are written as the unsigned number
                // they are, which LLVM reads at any width.
                Op::Const { ty, bits } => {
                    Constant::Fixed(vec![number(*ty, false, *bits).to_string()])
                }
                // A vector constant is one constant of LLVM, and no chain of
                // `insertelement` (`lang.md` 2.15).
                Op::ConstVector { ty, lanes } => {
                    if lanes.len() != ty.count() as usize {
                        return Err(broken(format!(
                            "a vector constant of {} lanes is of the type {}",
                            lanes.len(),
                            ty.text()
                        )));
                    }
                    Constant::Fixed(vec![vector_constant(*ty, lanes)])
                }
                Op::ConstNull => Constant::Fixed(vec!["null".to_string()]),
                Op::ConstString(id) => {
                    if program.string(*id).is_none() {
                        return Err(broken(format!("no string has the id {}", id.index())));
                    }
                    Constant::Fixed(vec![format!("@s.{}", id.index())])
                }
                Op::ConstData(id) => {
                    if program.data(*id).is_none() {
                        return Err(broken(format!("no constant has the id {}", id.index())));
                    }
                    Constant::Fixed(vec![format!("@d.{}", id.index())])
                }
                Op::ConstDeclared(id) => {
                    let Some(declared) = program.declared(*id) else {
                        return Err(broken(format!(
                            "no declared value has the id {}",
                            id.index()
                        )));
                    };
                    Constant::Fixed(vec![format!("@{}", declared.name)])
                }
                Op::ConstCode(id) => {
                    let callee = program
                        .function(*id)
                        .ok_or_else(|| broken(format!("no function has the id {}", id.index())))?;
                    if !is_name(&callee.name) {
                        return Err(broken(
                            "a function has a name the text form cannot write".to_string(),
                        ));
                    }
                    // A code address is `fastcc` and nothing else: the
                    // verifier refuses the address of a function of a cycle,
                    // which is what this checks, and `no_code_across_c` keeps
                    // a `code` leaf from coming out of C with C's convention.
                    if callee.cycle.is_some() {
                        return Err(broken(format!(
                            "`{}` is in a cycle, so its address cannot be taken",
                            callee.name
                        )));
                    }
                    Constant::Fixed(vec![format!("@f.{}", callee.name)])
                }
                Op::SizeOf(lay) => {
                    let size = layouts.of_lay(lay).ok_or_else(|| {
                        broken("this sizeof is of nothing the program has".into())
                    })?;
                    Constant::Fixed(vec![size.size.to_string()])
                }
                Op::Make {
                    variant,
                    ctor,
                    fields,
                } => Constant::Make {
                    variant: *variant,
                    ctor: *ctor,
                    fields: fields.clone(),
                },
                _ => continue,
            };
            let [value] = inst.results.as_slice() else {
                return Err(broken(format!(
                    "this instruction defines one value and {} are named",
                    inst.results.len()
                )));
            };
            match text {
                Constant::Fixed(operands) => {
                    found.insert(value.index(), operands);
                }
                Constant::Make {
                    variant,
                    ctor,
                    fields,
                } => {
                    makes.insert(value.index(), (variant, ctor, fields));
                }
            }
        }
    }
    resolve_makes(program, types, &makes, &mut found, function)?;
    Ok(found)
}

/// Works out the operands of every `make`. A field of one may be another, so
/// the deepest is worked out first, on a stack of its own and not on the Rust
/// stack.
fn resolve_makes(
    program: &Program,
    types: &BTreeMap<u32, Ty>,
    makes: &BTreeMap<u32, (VariantId, u32, Vec<ValueId>)>,
    found: &mut BTreeMap<u32, Vec<String>>,
    function: &Function,
) -> Result<(), EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let order: Vec<u32> = makes.keys().copied().collect();
    for start in order {
        let mut stack = vec![start];
        while let Some(top) = stack.last().copied() {
            if found.contains_key(&top) {
                stack.pop();
                continue;
            }
            let Some((variant, ctor, fields)) = makes.get(&top) else {
                return Err(broken(format!("the value v{top} is no make")));
            };
            // A field that is a `make` of its own is worked out first.
            let pending = fields.iter().find(|field| {
                let number = field.index();
                !found.contains_key(&number) && makes.contains_key(&number)
            });
            if let Some(field) = pending {
                let number = field.index();
                if stack.contains(&number) {
                    return Err(broken(format!("the make of v{number} holds itself")));
                }
                stack.push(number);
                continue;
            }
            let def = variant_def(program, *variant)?;
            let Some(holds) = def.ctor(*ctor) else {
                return Err(broken(format!(
                    "the variant `{}` has no constructor {ctor}",
                    def.name
                )));
            };
            if holds.fields.len() != fields.len() {
                return Err(broken(format!(
                    "the constructor {ctor} of `{}` holds {} fields and this make has {}",
                    def.name,
                    holds.fields.len(),
                    fields.len()
                )));
            }
            let mut lists = Vec::with_capacity(fields.len());
            for (field, want) in fields.iter().zip(&holds.fields) {
                let number = field.index();
                let Some(ty) = types.get(&number) else {
                    return Err(broken(format!("the value v{number} has no definition")));
                };
                if ty != want {
                    return Err(broken(format!(
                        "the value v{number} is not the type the constructor {ctor} of `{}` holds",
                        def.name
                    )));
                }
                let operands = match found.get(&number) {
                    Some(operands) => operands.clone(),
                    None => names_for(*field, scalars_of(program, *ty)?),
                };
                lists.push(operands);
            }
            let operands = make_operands(program, *variant, *ctor, &lists)?;
            found.insert(top, operands);
            stack.pop();
        }
    }
    Ok(())
}

/// Checks every arm of every `switch` of a function before a line is written:
/// the constructor exists, and the block of the arm takes exactly the leaves
/// that constructor holds.
///
/// The `phi`s of a block are written where the block is, which may be before
/// the `switch` that goes to it, and an arm that carries a field into a block
/// that does not take it would write IR that says one thing and means another.
fn check_arms(
    program: &Program,
    types: &BTreeMap<u32, Ty>,
    function: &Function,
) -> Result<(), EmitError> {
    for (index, block) in function.blocks.iter().enumerate() {
        let End::Switch { on, arms } = &block.end else {
            continue;
        };
        let broken = |what: String| {
            EmitError::Broken(format!(
                "in the function `{}`, block b{index}: {what}",
                function.name
            ))
        };
        // A `switch` on something that is not a variant is reported where the
        // end is written, with the rest of what that end needs.
        let Some(Ty::Variant(id)) = types.get(&on.index()).copied() else {
            continue;
        };
        let def = variant_def(program, id)?;
        for (ctor, target) in arms {
            let Some(holds) = def.ctor(*ctor) else {
                return Err(broken(format!(
                    "the variant `{}` has no constructor {ctor}",
                    def.name
                )));
            };
            let Some(found) = function.block(*target) else {
                return Err(broken(format!(
                    "no block has the number {}",
                    target.index()
                )));
            };
            let takes: Vec<Ty> = found.params.iter().map(|(_, ty)| *ty).collect();
            if takes != holds.fields {
                return Err(broken(format!(
                    "the arm for the constructor {ctor} of `{}` carries {:?} into the block b{}, which takes {:?}",
                    def.name,
                    holds.fields,
                    target.index(),
                    takes
                )));
            }
        }
    }
    Ok(())
}

/// The edges into each block of a function, in the order the emitter writes
/// them. The block a constructor a proof ruled out goes to takes nothing, so
/// it is left out here.
fn edges(
    program: &Program,
    types: &BTreeMap<u32, Ty>,
    function: &Function,
) -> Result<Vec<Vec<Edge>>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut edges: Vec<Vec<Edge>> = (0..function.blocks.len()).map(|_| Vec::new()).collect();
    for (index, block) in function.blocks.iter().enumerate() {
        let going: Vec<(BlockId, Edge)> = match &block.end {
            End::Jump { to, args } => vec![(
                *to,
                Edge::Jump {
                    from: index,
                    args: args.clone(),
                },
            )],
            // An arm carries the fields of its constructor, and a constructor
            // that holds fields needs an edge block of its own: one predecessor
            // cannot give one `phi` two values.
            End::Switch { on, arms } => {
                let variant = match types.get(&on.index()) {
                    Some(Ty::Variant(id)) => Some(*id),
                    _ => None,
                };
                arms.iter()
                    .map(|(ctor, target)| {
                        let holds = variant
                            .and_then(|id| program.variant(id))
                            .and_then(|def| def.ctor(*ctor))
                            .is_some_and(|found| !found.fields.is_empty());
                        let edge = if holds {
                            Edge::Arm {
                                from: index,
                                on: *on,
                                ctor: *ctor,
                            }
                        } else {
                            Edge::Jump {
                                from: index,
                                args: Vec::new(),
                            }
                        };
                        (*target, edge)
                    })
                    .collect()
            }
            _ => Vec::new(),
        };
        for (to, edge) in going {
            let slot = edges
                .get_mut(to.index() as usize)
                .ok_or_else(|| broken(format!("no block has the number {}", to.index())))?;
            slot.push(edge);
        }
    }
    Ok(edges)
}

/// The label the end of each block stands in. A load or a store of a variant
/// that moves with a branch splits its block, so what comes after it stands in
/// the join of the last one.
fn ends(
    program: &Program,
    layouts: &Layouts,
    types: &BTreeMap<u32, Ty>,
    function: &Function,
) -> Vec<String> {
    let mut found = Vec::with_capacity(function.blocks.len());
    for (index, block) in function.blocks.iter().enumerate() {
        let mut label = format!("b{index}");
        for (number, inst) in block.insts.iter().enumerate() {
            let moved = match &inst.op {
                Op::Load { ty, .. } => *ty,
                Op::Store { value, .. } => match types.get(&value.index()) {
                    Some(ty) => *ty,
                    // A value with no definition is a broken program, which the
                    // writing of the instruction says; nothing splits here.
                    None => continue,
                },
                // A struct that crosses to C may hold a variant that moves with
                // a branch, and the call then closes with a jump to its join.
                Op::CallSymbol { symbol, .. } | Op::CallSymbolInto { symbol, .. } => {
                    let opens = program
                        .symbol(*symbol)
                        .is_some_and(|def| symbol_splits(program, layouts, def));
                    if opens {
                        label = format!("b{index}.i{number}.join");
                    }
                    continue;
                }
                _ => continue,
            };
            if splits(program, layouts, moved) {
                label = format!("b{index}.i{number}.join");
            }
        }
        found.push(label);
    }
    found
}

/// The tag of a variant with fields, which is a word, from the bit that picks
/// its constructor: 0 for constructor 0 and 1 for constructor 1.
fn widen_tag(out: &mut String, bit: &str, tag: &str) {
    let _ = writeln!(out, "  {tag} = zext i1 {bit} to {WORD}");
}
