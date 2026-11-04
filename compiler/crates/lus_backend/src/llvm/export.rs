//! The entry of an export: the function C calls under the name the linker
//! sees (`lang.md` 5).
//!
//! A function of the program takes and gives back scalars with the
//! convention of the emitter. C calls with its own, and hands a struct over
//! as the C ABI of the target says ([`crate::abi`]). So an export is a
//! function of C's convention that takes what C hands it, turns it into the
//! scalars of the function, calls it, and gives its result back as C takes
//! it. It is a call site of a C symbol read the other way round: what
//! `callsymbol` writes into a block of memory and hands over, the entry
//! receives and reads out of one. A struct that holds a value held in
//! memory is not read out: the function takes the address of the block it
//! is in, and writes such a result into the block C passed for it.
//!
//! Everything C hands over is frozen, as everything C gives back is: C is
//! outside what the checker proved, and the parameters of the function are
//! `noundef`. A word that goes back to C is frozen too, since a variant
//! writes the payload of its live constructor only.
//!
//! A second export of one function with the same C types is an alias of the
//! first, and no code.

use std::fmt::Write as _;

use crate::abi::{
    Crossing, Pass, Word, block_type, parameter_words, result_words, sret_parameter,
    struct_parameters, struct_result, whole_type, word_offset, words_stay_whole,
};
use crate::layout::Layouts;
use crate::llvm::func::{BLOCK_ALIGN, convention};
use crate::llvm::memory::{At, Mem, Step, field_addr};
use crate::llvm::text::Names;
use crate::llvm::ty::{
    ctype_extension, ctype_is_a_bit, ctype_text, no_code_across_c, results_defined, results_text,
    scalar_types, scalars_defined, symbol_crossings,
};
use crate::llvm::variant::{BYTE, defined};
use crate::llvm::{Dialect, EmitError};
use crate::rir::build::is_name;
use crate::rir::{CType, Export, Program, Symbol, Ty};

/// The address C gives for a result that comes back through memory.
const RESULT: &str = "%result";

/// One entry, written.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Entry {
    /// The whole function, with the comment line that names it.
    pub text: String,
    /// Its LLVM function type, which an alias of it is written with.
    pub ty: String,
}

/// The line that makes `export` another name of the entry `first`, whose
/// function type is `ty`.
pub fn alias_text(export: &Export, first: &Export, ty: &str) -> String {
    format!(
        "; the export {}, another name of {}\n@{} = alias {ty}, ptr @{}\n",
        export.name, first.name, export.name, first.name
    )
}

/// What writing one entry keeps: the names it makes up, the lines of its
/// entry block, and the label its last line stands in.
struct Writer<'a> {
    program: &'a Program,
    layouts: &'a Layouts,
    dialect: Dialect,
    names: Names,
    /// Every `alloca`, which stands first.
    allocas: String,
    body: String,
    here: String,
}

impl Writer<'_> {
    /// One `alloca` for a struct that crosses, and its name.
    fn block_of_memory(&mut self, size: u64) -> String {
        let address = self.names.take();
        let _ = writeln!(
            self.allocas,
            "  {address} = alloca {}, align {BLOCK_ALIGN}",
            block_type(size)
        );
        address
    }

    /// The address of the byte `offset` of a block of memory, where one of
    /// its words sits.
    fn word_address(&mut self, base: &str, offset: u64) -> String {
        if offset == 0 {
            return base.to_string();
        }
        let name = self.names.take();
        self.body.push_str(&field_addr(&name, base, offset, false));
        name
    }

    /// True when a leaf sits at an offset its alignment does not divide, as
    /// a field at alignment 1 may.
    fn loose(&self, ty: Ty, offset: u64) -> bool {
        self.layouts
            .of_ty(ty)
            .is_some_and(|found| found.align > 1 && !offset.is_multiple_of(found.align))
    }

    /// Reads the leaves of a struct out of the memory at `base`, each frozen,
    /// and gives the scalars of each with their types.
    fn read_leaves(
        &mut self,
        path: &str,
        base: &str,
        crossing: &Crossing,
    ) -> Result<Vec<(&'static str, String)>, EmitError> {
        let mut found = Vec::new();
        for (number, leaf) in crossing.leaves.iter().enumerate() {
            let kinds = scalar_types(self.program, leaf.ty)?;
            let raw: Vec<String> = kinds.iter().map(|_| self.names.take()).collect();
            let below = format!("{path}.l{number}");
            let here = self.here.clone();
            let loose = self.loose(leaf.ty, leaf.offset);
            let mut mem = Mem::new(self.program, self.layouts, &mut self.names).unaligned(loose);
            self.here = mem.load(
                &mut self.body,
                Step {
                    path: &below,
                    here: &here,
                },
                At {
                    base,
                    offset: leaf.offset,
                },
                leaf.ty,
                &raw,
            )?;
            for (kind, raw) in kinds.iter().zip(&raw) {
                let frozen = self.names.take();
                let _ = writeln!(self.body, "  {frozen} = freeze {kind} {raw}");
                found.push((*kind, frozen));
            }
        }
        Ok(found)
    }

    /// Writes the leaves of a struct into the memory at `base`. `scalars`
    /// holds the scalars of every leaf, in order.
    fn write_leaves(
        &mut self,
        base: &str,
        crossing: &Crossing,
        scalars: &[String],
    ) -> Result<(), EmitError> {
        let mut rest = scalars;
        for (number, leaf) in crossing.leaves.iter().enumerate() {
            let count = scalar_types(self.program, leaf.ty)?.len();
            let Some((own, after)) = rest.split_at_checked(count) else {
                return Err(EmitError::Broken(
                    "an export gives back fewer scalars than its C type holds".to_string(),
                ));
            };
            rest = after;
            let below = format!("r.l{number}");
            let here = self.here.clone();
            let loose = self.loose(leaf.ty, leaf.offset);
            let mut mem = Mem::new(self.program, self.layouts, &mut self.names).unaligned(loose);
            self.here = mem.store(
                &mut self.body,
                Step {
                    path: &below,
                    here: &here,
                },
                At {
                    base,
                    offset: leaf.offset,
                },
                leaf.ty,
                own,
            )?;
        }
        if !rest.is_empty() {
            return Err(EmitError::Broken(
                "an export gives back more scalars than its C type holds".to_string(),
            ));
        }
        Ok(())
    }

    /// One parameter that crosses on its own, as the scalar of the function:
    /// frozen, and narrowed or widened to what the function holds.
    fn direct_in(&mut self, ctype: CType, name: &str) -> Result<(&'static str, String), EmitError> {
        let ty = ctype_text(self.program, ctype)?;
        let frozen = self.names.take();
        let _ = writeln!(self.body, "  {frozen} = freeze {ty} {name}");
        if ctype == CType::Int {
            let wide = self.names.take();
            let _ = writeln!(self.body, "  {wide} = sext i32 {frozen} to i64");
            return Ok(("i64", wide));
        }
        if ctype_is_a_bit(self.program, ctype)? {
            let bit = self.names.take();
            let _ = writeln!(self.body, "  {bit} = trunc {ty} {frozen} to i1");
            return Ok(("i1", bit));
        }
        if ctype == CType::Leaf(Ty::Byte) {
            // C hands over a number, and a byte that is a number is that
            // number: no instruction of the machine.
            let byte = self.names.take();
            let _ = writeln!(self.body, "  {byte} = bitcast {ty} {frozen} to {BYTE}");
            return Ok((BYTE, byte));
        }
        Ok((ty, frozen))
    }

    /// The one scalar of a result that crosses on its own, as C takes it.
    fn direct_out(&mut self, ctype: CType, operand: &str) -> Result<String, EmitError> {
        let ty = ctype_text(self.program, ctype)?;
        if ctype == CType::Int {
            let narrow = self.names.take();
            let _ = writeln!(self.body, "  {narrow} = trunc i64 {operand} to i32");
            return Ok(narrow);
        }
        if ctype_is_a_bit(self.program, ctype)? {
            let wide = self.names.take();
            let _ = writeln!(self.body, "  {wide} = zext i1 {operand} to {ty}");
            return Ok(wide);
        }
        if ctype == CType::Leaf(Ty::Byte) {
            // C takes an `unsigned char`, a number, so the byte is turned
            // into the number it is.
            let number = self.names.take();
            if self.dialect.byte_type {
                let cast = self.names.take();
                let _ = writeln!(self.body, "  {cast} = bytecast {BYTE} {operand} to {ty}");
                let _ = writeln!(self.body, "  {number} = freeze {ty} {cast}");
            } else {
                let _ = writeln!(self.body, "  {number} = freeze {BYTE} {operand}");
            }
            return Ok(number);
        }
        Ok(operand.to_string())
    }
}

/// The entry of one export, for the target of `layouts`.
pub fn entry_text(
    program: &Program,
    layouts: &Layouts,
    dialect: Dialect,
    export: &Export,
) -> Result<Entry, EmitError> {
    let broken = |what: &str| EmitError::Broken(format!("the export `{}` {what}", export.name));
    if !is_name(&export.name) {
        return Err(EmitError::Broken(
            "an export has a name the text form cannot write".to_string(),
        ));
    }
    let function = program
        .function(export.func)
        .ok_or_else(|| broken("names a function the program does not have"))?;
    if function.cycle.is_some() {
        return Err(broken("names a function of a cycle"));
    }
    // What crosses is what a symbol of these C types hands over.
    let symbol = Symbol {
        name: export.name.clone(),
        params: export.params.clone(),
        variadic: false,
        result: export.result,
    };
    no_code_across_c(program, &symbol)?;
    let target = layouts.target();
    let crossings = symbol_crossings(program, layouts, &symbol)?;
    let mut w = Writer {
        program,
        layouts,
        dialect,
        names: Names::new(),
        allocas: String::new(),
        body: String::new(),
        here: "b0".to_string(),
    };

    // What C hands over, as the list of the head and as the types alone.
    let mut list: Vec<String> = Vec::new();
    let mut types: Vec<String> = Vec::new();
    let mut ret = "void".to_string();
    let mut extension = "";
    match (export.result, crossings.abi.result, &crossings.result) {
        (None, _, _) => {}
        (Some(ctype), Some(Pass::Direct), _) => {
            ret = ctype_text(program, ctype)?.to_string();
            extension = ctype_extension(ctype);
        }
        (Some(_), Some(pass @ Pass::Words(_)), Some(crossing)) => {
            ret = struct_result(target, pass, crossing)
                .ok_or_else(|| broken("gives back a struct of no LLVM type"))?;
        }
        (Some(_), Some(Pass::Memory { size }), Some(crossing)) => {
            list.push(format!("{} {RESULT}", sret_parameter(size, crossing.align)));
            types.push("ptr".to_string());
        }
        _ => return Err(broken("gives back what has no C type")),
    }

    // The scalars the function takes, read out of what C handed over.
    let mut args: Vec<(&'static str, String)> = Vec::new();
    for (index, ctype) in export.params.iter().enumerate() {
        let (Some(pass), Some(crossing)) = (
            crossings.abi.params.get(index).copied(),
            crossings.params.get(index),
        ) else {
            return Err(broken("takes what has no C type"));
        };
        let name = format!("%a{index}");
        let path = format!("a{index}");
        // A struct that holds a value held in memory is read where C put it
        // (`lang.md` 5): the function takes the address of the block.
        let block = export.at.get(index).copied().unwrap_or(false);
        match pass {
            Pass::Direct if block => {
                return Err(broken("takes through a block what crosses on its own"));
            }
            Pass::Direct => {
                let ty = ctype_text(program, *ctype)?;
                list.push(match ctype_extension(*ctype) {
                    "" => format!("{ty} {name}"),
                    extension => format!("{ty} {extension} {name}"),
                });
                types.push(ty.to_string());
                args.push(w.direct_in(*ctype, &name)?);
            }
            Pass::Words(_) => {
                let words = parameter_words(target, crossing);
                let place = w.block_of_memory(crossing.size);
                let handed: Vec<String> = if words_stay_whole(target) {
                    let whole = whole_type(crossing, &words);
                    list.push(format!("{whole} {name}"));
                    types.push(whole.clone());
                    if words.len() == 1 && !crossing.homogeneous {
                        vec![name.clone()]
                    } else {
                        let mut pieces = Vec::with_capacity(words.len());
                        for at in 0..words.len() {
                            let piece = w.names.take();
                            let _ =
                                writeln!(w.body, "  {piece} = extractvalue {whole} {name}, {at}");
                            pieces.push(piece);
                        }
                        pieces
                    }
                } else {
                    let mut pieces = Vec::with_capacity(words.len());
                    for (at, word) in words.iter().enumerate() {
                        let piece = format!("{name}.{at}");
                        list.push(format!("{} {piece}", word.text()));
                        types.push(word.text());
                        pieces.push(piece);
                    }
                    pieces
                };
                for (at, (word, piece)) in words.iter().zip(&handed).enumerate() {
                    let address = w.word_address(&place, word_offset(crossing, at));
                    let _ = writeln!(
                        w.body,
                        "  store {} {piece}, ptr {address}, align {BLOCK_ALIGN}",
                        word.text()
                    );
                }
                if block {
                    args.push(("ptr", place));
                } else {
                    args.extend(w.read_leaves(&path, &place, crossing)?);
                }
            }
            Pass::Memory { .. } => {
                let texts = struct_parameters(target, pass, crossing);
                let head = texts
                    .first()
                    .ok_or_else(|| broken("takes a struct that crosses as no argument"))?;
                list.push(format!("{head} {name}"));
                types.push("ptr".to_string());
                if block {
                    args.push(("ptr", name));
                } else {
                    args.extend(w.read_leaves(&path, &name, crossing)?);
                }
            }
        }
    }

    // A result written into a block: the one C passed, or one of this
    // frame that the words C takes are read out of.
    let into = match (export.into, crossings.abi.result, &crossings.result) {
        (false, _, _) => None,
        (true, Some(Pass::Memory { .. }), Some(_)) => Some(RESULT.to_string()),
        (true, Some(Pass::Words(_)), Some(crossing)) => Some(w.block_of_memory(crossing.size)),
        (true, _, _) => return Err(broken("gives back through a block what crosses on its own")),
    };
    if let Some(place) = &into {
        args.push(("ptr", place.clone()));
    }

    // The call, with the convention of the function.
    let takes: Vec<&'static str> = {
        let mut found = Vec::new();
        for (_, ty) in function.params() {
            found.extend(scalar_types(program, *ty)?);
        }
        found
    };
    let given: Vec<&'static str> = args.iter().map(|(kind, _)| *kind).collect();
    if takes != given {
        return Err(broken("does not hand its function what it takes"));
    }
    let always: Vec<bool> = {
        let mut found = Vec::new();
        for (_, ty) in function.params() {
            found.extend(scalars_defined(program, *ty)?);
        }
        found
    };
    let handed: Vec<String> = args
        .iter()
        .zip(&always)
        .map(|((kind, operand), always)| {
            let attribute = if *always { defined(kind) } else { "" };
            format!("{kind}{attribute} {operand}")
        })
        .collect();
    let whole = results_text(program, &function.results)?;
    let kinds = {
        let mut found = Vec::new();
        for ty in &function.results {
            found.extend(scalar_types(program, *ty)?);
        }
        found
    };
    let call = format!(
        "call {} {}{whole} @f.{}({})",
        convention(function),
        if whole == "void" || whole.contains(BYTE) || !results_defined(program, &function.results)?
        {
            ""
        } else {
            "noundef "
        },
        function.name,
        handed.join(", ")
    );
    let scalars: Vec<String> = match kinds.len() {
        0 => {
            let _ = writeln!(w.body, "  {call}");
            Vec::new()
        }
        1 => {
            let given = w.names.take();
            let _ = writeln!(w.body, "  {given} = {call}");
            vec![given]
        }
        count => {
            let given = w.names.take();
            let _ = writeln!(w.body, "  {given} = {call}");
            let mut pieces = Vec::with_capacity(count);
            for slot in 0..count {
                let piece = w.names.take();
                let _ = writeln!(w.body, "  {piece} = extractvalue {whole} {given}, {slot}");
                pieces.push(piece);
            }
            pieces
        }
    };

    // What goes back, as C takes it.
    match (export.result, crossings.abi.result, &crossings.result) {
        (None, _, _) => {
            if !scalars.is_empty() {
                return Err(broken("gives nothing back and its function does"));
            }
            w.body.push_str("  ret void\n");
        }
        (Some(ctype), Some(Pass::Direct), _) => {
            let [only] = scalars.as_slice() else {
                return Err(broken("gives back one scalar and its function does not"));
            };
            let value = w.direct_out(ctype, only)?;
            let _ = writeln!(w.body, "  ret {ret} {value}");
        }
        (Some(_), Some(Pass::Words(_)), Some(crossing)) => {
            let place = match into {
                Some(place) => place,
                None => {
                    let place = w.block_of_memory(crossing.size);
                    w.write_leaves(&place, crossing, &scalars)?;
                    place
                }
            };
            let words: Vec<Word> = result_words(target, crossing);
            let mut loaded = Vec::with_capacity(words.len());
            for (at, word) in words.iter().enumerate() {
                let address = w.word_address(&place, word_offset(crossing, at));
                let raw = w.names.take();
                let _ = writeln!(
                    w.body,
                    "  {raw} = load {}, ptr {address}, align {BLOCK_ALIGN}",
                    word.text()
                );
                let frozen = w.names.take();
                let _ = writeln!(w.body, "  {frozen} = freeze {} {raw}", word.text());
                loaded.push(frozen);
            }
            let value = if let [only] = loaded.as_slice() {
                only.clone()
            } else {
                let mut held = "poison".to_string();
                for (at, (word, name)) in words.iter().zip(&loaded).enumerate() {
                    let next = w.names.take();
                    let _ = writeln!(
                        w.body,
                        "  {next} = insertvalue {ret} {held}, {} {name}, {at}",
                        word.text()
                    );
                    held = next;
                }
                held
            };
            let _ = writeln!(w.body, "  ret {ret} {value}");
        }
        (Some(_), Some(Pass::Memory { .. }), Some(crossing)) => {
            if into.is_none() {
                w.write_leaves(RESULT, crossing, &scalars)?;
            }
            w.body.push_str("  ret void\n");
        }
        _ => return Err(broken("gives back what has no C type")),
    }

    let mut text = String::new();
    let _ = writeln!(text, "; the export {}, for {}", export.name, function.name);
    let attribute = match extension {
        "" => String::new(),
        extension => format!("{extension} "),
    };
    let _ = writeln!(
        text,
        "define {attribute}{ret} @{}({}) nounwind {{",
        export.name,
        list.join(", ")
    );
    text.push_str("b0:\n");
    text.push_str(&w.allocas);
    text.push_str(&w.body);
    text.push_str("}\n");
    Ok(Entry {
        text,
        ty: format!("{ret} ({})", types.join(", ")),
    })
}
