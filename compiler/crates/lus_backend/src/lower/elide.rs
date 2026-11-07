//! The copies of a held value that are the same memory, dropped from the
//! lowered program (`lang.md` 5).
//!
//! A value of more leaves than a value lists is the address of a block, and
//! the lowering moves it with `memcpy` or `memmove`: into a cell, out of a
//! cell, and into the slot a caller passes for a result. A copy of a whole
//! block is dropped where the two blocks can be one:
//!
//! - into a slot that nothing writes after it, from a block that nothing
//!   writes while the slot is read: the slot is that block, as LLVM puts a
//!   constant in place of an `alloca` that is only copied from it;
//! - from a slot of the frame that nothing reads or writes after it: the
//!   slot it fills is that slot, as rustc's destination propagation does;
//! - from a slot of the frame into the slot the caller passed for the
//!   result: the slot is the caller's from the start, as C++ makes a
//!   returned prvalue in place, so a function writes `[e; n]` or the result
//!   of a call straight there;
//! - of a block onto itself, which the first rule leaves where a cell is
//!   read and written back.
//!
//! A copy into one field of a slot, a held array of a record cell, is
//! dropped by the first rule too, when no other address of the slot
//! reaches that field: the field is the block it was filled from, and the
//! rest of the slot stays.
//!
//! Which instruction may write a block is read from the function, and, for
//! a block passed to another function, from what that function does with
//! the parameter. That is read once, before any copy is dropped: dropping
//! one gives no parameter a write or a hand-off it did not have, so it
//! stays true.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::rir::{
    CArg, End, FuncId, Function, Lay, LayoutId, Op, Program, StructDef, SymbolId, ValueId,
};

/// What a parameter of a function is, as the lowering made it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Role {
    /// Nothing is known of it.
    #[default]
    Other,
    /// The block of a value held in memory: nothing writes it while the
    /// call runs.
    Held,
    /// A slot the caller passes for a held part of the result: the function
    /// writes it before it returns, and the caller reads it after.
    Out,
    /// The cell of a binder given back in place: only this call reaches it
    /// while it runs.
    InPlace,
}

/// The role of each parameter of the entry block, by function. A function
/// with no entry has no known role.
pub type Roles = BTreeMap<FuncId, Vec<Role>>;

/// Drops every copy of a held value that the rules of the module allow.
pub fn elide(program: &mut Program, roles: &Roles) {
    let symbols = Symbols::of(program);
    let classes = classes(program, &symbols);
    let layouts = &program.layouts;
    for (index, function) in program.functions.iter_mut().enumerate() {
        let func = FuncId::new(u32::try_from(index).unwrap_or(u32::MAX));
        let roles = roles.get(&func).map_or(&[][..], Vec::as_slice);
        let ask = Ask {
            symbols: &symbols,
            classes: &classes,
            roles,
            layouts,
        };
        // Each turn drops at least one copy, so this ends.
        let mut dropped = false;
        while let Some(change) = ask.find(function) {
            change.apply(function);
            dropped = true;
        }
        if dropped {
            drop_sizes(function);
        }
    }
}

/// Drops each size that nothing uses any more: a dropped copy leaves the
/// one it was given.
fn drop_sizes(function: &mut Function) {
    let index = Index::of(function);
    for block in &mut function.blocks {
        block.insts.retain(|inst| {
            !matches!(inst.op, Op::SizeOf(_))
                || inst
                    .results
                    .iter()
                    .any(|value| !index.uses(*value).is_empty())
        });
    }
}

/// The C functions that copy and fill memory.
#[derive(Default)]
struct Symbols {
    /// `memcpy`: a copy of blocks that do not overlap.
    copy: BTreeSet<SymbolId>,
    /// `memmove`: a copy of blocks that may overlap.
    moves: BTreeSet<SymbolId>,
    /// `memset`.
    fill: BTreeSet<SymbolId>,
}

impl Symbols {
    fn of(program: &Program) -> Self {
        let mut found = Symbols::default();
        for (index, symbol) in program.symbols.iter().enumerate() {
            if symbol.params.len() != 3 {
                continue;
            }
            let id = SymbolId::new(u32::try_from(index).unwrap_or(u32::MAX));
            match symbol.name.as_str() {
                "memcpy" => found.copy.insert(id),
                "memmove" => found.moves.insert(id),
                "memset" => found.fill.insert(id),
                _ => false,
            };
        }
        found
    }
}

/// What a function may do through one of its parameters.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Class {
    /// It may write through it.
    writes: bool,
    /// It may hand the address on where it is no longer followed.
    escapes: bool,
}

/// The class of each parameter of the entry block, by function: the least
/// that holds of every function at once, since a function may pass a
/// parameter on to another, and to itself.
fn classes(program: &Program, symbols: &Symbols) -> Vec<Vec<Class>> {
    let indices: Vec<Index> = program.functions.iter().map(Index::of).collect();
    let mut classes: Vec<Vec<Class>> = program
        .functions
        .iter()
        .map(|function| vec![Class::default(); entry_params(function).len()])
        .collect();
    // A class only ever turns from false to true, so this ends.
    loop {
        let mut changed = false;
        for (at, function) in program.functions.iter().enumerate() {
            let Some(index) = indices.get(at) else {
                continue;
            };
            let ask = Ask {
                symbols,
                classes: &classes,
                roles: &[],
                layouts: &program.layouts,
            };
            let found: Vec<Class> = entry_params(function)
                .iter()
                .map(|param| {
                    let mut uses = Vec::new();
                    ask.accesses(function, index, *param, &mut uses);
                    Class {
                        writes: uses.iter().any(|(_, access)| *access == Access::Write),
                        escapes: uses.iter().any(|(_, access)| *access == Access::Escape),
                    }
                })
                .collect();
            if let Some(slot) = classes.get_mut(at)
                && *slot != found
            {
                *slot = found;
                changed = true;
            }
        }
        if !changed {
            return classes;
        }
    }
}

/// The parameters of the entry block of a function.
fn entry_params(function: &Function) -> Vec<ValueId> {
    function
        .blocks
        .first()
        .map(|block| block.params.iter().map(|(value, _)| *value).collect())
        .unwrap_or_default()
}

/// A place in a function: a block, and an instruction of it, or its end at
/// the number of its instructions.
type At = (usize, usize);

/// What one use of an address does with it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Access {
    /// Neither reads nor writes through it: it compares it, or takes its
    /// number.
    None,
    /// Reads through it.
    Read,
    /// Writes through it.
    Write,
    /// Hands it on where it is no longer followed.
    Escape,
}

/// Where each value of a function is defined and used, and where each
/// block goes.
struct Index {
    /// The place of the instruction that defines a value, or the block
    /// that takes it as a parameter with no instruction.
    defs: BTreeMap<ValueId, (usize, Option<usize>)>,
    /// Every place that uses a value, once for each use.
    uses: BTreeMap<ValueId, Vec<At>>,
    /// The blocks each block goes to.
    next: Vec<Vec<usize>>,
}

impl Index {
    fn of(function: &Function) -> Self {
        let mut defs = BTreeMap::new();
        let mut uses: BTreeMap<ValueId, Vec<At>> = BTreeMap::new();
        let mut next = Vec::with_capacity(function.blocks.len());
        for (b, block) in function.blocks.iter().enumerate() {
            for (value, _) in &block.params {
                defs.insert(*value, (b, None));
            }
            for (k, inst) in block.insts.iter().enumerate() {
                for value in &inst.results {
                    defs.insert(*value, (b, Some(k)));
                }
                for value in operands(&inst.op) {
                    uses.entry(value).or_default().push((b, k));
                }
            }
            let end = block.insts.len();
            for value in end_operands(&block.end) {
                uses.entry(value).or_default().push((b, end));
            }
            next.push(targets(&block.end));
        }
        Index { defs, uses, next }
    }

    fn uses(&self, value: ValueId) -> &[At] {
        self.uses.get(&value).map_or(&[], Vec::as_slice)
    }

    /// The instruction that defines a value, if one does.
    fn def<'f>(&self, function: &'f Function, value: ValueId) -> Option<(At, &'f Op)> {
        let (b, k) = self.defs.get(&value).copied()?;
        let k = k?;
        let op = &function.blocks.get(b)?.insts.get(k)?.op;
        Some(((b, k), op))
    }

    /// Whether `later` may run after `at` in one call: later in the same
    /// block, or in a block reached from it.
    fn after(&self, at: At) -> impl Fn(At) -> bool + '_ {
        let mut reached = BTreeSet::new();
        let mut queue: VecDeque<usize> = self.next.get(at.0).cloned().unwrap_or_default().into();
        while let Some(block) = queue.pop_front() {
            if reached.insert(block) {
                queue.extend(self.next.get(block).cloned().unwrap_or_default());
            }
        }
        move |later: At| reached.contains(&later.0) || (later.0 == at.0 && later.1 > at.1)
    }

    /// Whether `later` may run after `at` before the place `again` runs
    /// again: a path through the block of `again` runs all of it.
    fn after_until(&self, at: At, again: At) -> impl Fn(At) -> bool + '_ {
        let mut reached = BTreeSet::new();
        let mut queue: VecDeque<usize> = self.next.get(at.0).cloned().unwrap_or_default().into();
        while let Some(block) = queue.pop_front() {
            if block != again.0 && reached.insert(block) {
                queue.extend(self.next.get(block).cloned().unwrap_or_default());
            }
        }
        let first = match at.0 == again.0 && at.1 < again.1 {
            true => again.1,
            false => usize::MAX,
        };
        move |later: At| {
            reached.contains(&later.0) || (later.0 == at.0 && later.1 > at.1 && later.1 <= first)
        }
    }
}

/// The blocks an end goes to.
fn targets(end: &End) -> Vec<usize> {
    match end {
        End::Jump { to, .. } => vec![to.index() as usize],
        End::Switch { arms, .. } => arms.iter().map(|(_, to)| to.index() as usize).collect(),
        End::Return(_) | End::TailCall { .. } | End::Unreachable => Vec::new(),
    }
}

/// The values an end uses.
pub(crate) fn end_operands(end: &End) -> Vec<ValueId> {
    match end {
        End::Jump { args, .. } | End::TailCall { args, .. } | End::Return(args) => args.clone(),
        End::Switch { on, .. } => vec![*on],
        End::Unreachable => Vec::new(),
    }
}

/// The values an instruction uses, in order.
pub(crate) fn operands(op: &Op) -> Vec<ValueId> {
    let mut op = op.clone();
    operands_mut(&mut op)
        .into_iter()
        .map(|value| *value)
        .collect()
}

/// The values an instruction uses, to be replaced.
pub(crate) fn operands_mut(op: &mut Op) -> Vec<&mut ValueId> {
    match op {
        Op::ConstI64(_)
        | Op::Const { .. }
        | Op::ConstVector { .. }
        | Op::ConstNull
        | Op::ConstString(_)
        | Op::ConstCode(_)
        | Op::ConstData(_)
        | Op::ConstDeclared(_)
        | Op::SizeOf(_)
        | Op::Fence { .. }
        | Op::Slot(_) => Vec::new(),
        Op::Equal { a, b, .. }
        | Op::Unequal { a, b, .. }
        | Op::Int { a, b, .. }
        | Op::IntChecked { a, b, .. }
        | Op::IntCompare { a, b, .. }
        | Op::FloatCompare { a, b, .. }
        | Op::VectorInt { a, b, .. }
        | Op::VectorCompare { a, b, .. }
        | Op::Shuffle { a, b, .. } => vec![a, b],
        Op::Splat { a, .. } | Op::VectorUnary { a, .. } | Op::VectorReduce { a, .. } => vec![a],
        Op::Extract { v, index, .. } => vec![v, index],
        Op::Insert { v, index, a, .. } => vec![v, index, a],
        Op::VectorSelect { mask, a, b, .. } => vec![mask, a, b],
        Op::Convert { a, .. }
        | Op::ConvertChecked { a, .. }
        | Op::IntUnary { a, .. }
        | Op::Bitcast { a, .. }
        | Op::FloatTest { a, .. }
        | Op::FloatToInt { a, .. }
        | Op::IntToFloat { a, .. }
        | Op::FloatConvert { a, .. } => vec![a],
        Op::FloatSign { a, b, .. } => {
            let mut all = vec![a];
            all.extend(b.as_mut());
            all
        }
        Op::FloatArith { a, b, c, .. } => {
            let mut all = vec![a];
            all.extend(b.as_mut());
            all.extend(c.as_mut());
            all
        }
        Op::IntWide { a, b, carry, .. } => {
            let mut all = vec![a, b];
            all.extend(carry.as_mut());
            all
        }
        Op::Make { fields, .. } => fields.iter_mut().collect(),
        Op::FieldAddr { base, .. } => vec![base],
        Op::ElemAddr { base, index, .. } => vec![base, index],
        Op::Load { from, .. } | Op::AtomicLoad { from, .. } => vec![from],
        Op::Store { to, value, .. } | Op::AtomicStore { to, value, .. } => vec![to, value],
        Op::AtomicExchange {
            at,
            expected,
            desired,
            ..
        } => vec![at, expected, desired],
        Op::AtomicRmw { at, by, .. } => vec![at, by],
        Op::ByteOf { number } => vec![number],
        Op::NumberOf { byte } | Op::Freeze { byte } => vec![byte],
        Op::Address { of } | Op::Expose { of } => vec![of],
        Op::Offset { base, by } => vec![base, by],
        Op::FromExposed { number } => vec![number],
        Op::ThreadCreate { handle, arg, .. } => vec![handle, arg],
        Op::ThreadJoin { thread } => vec![thread],
        Op::Alloca { count, .. } => vec![count],
        Op::Call { args, .. } => args.iter_mut().collect(),
        Op::CallCode { code, args, .. } => {
            let mut all = vec![code];
            all.extend(args.iter_mut());
            all
        }
        Op::CallSymbol { args, .. } => c_operands(args),
        Op::CallSymbolInto { args, into, .. } => {
            let mut all = c_operands(args);
            all.push(into);
            all
        }
    }
}

/// What a call of a C function that copies nothing does with an address
/// among its arguments, or `None` when it is none of them. C gets a copy of
/// a block it is handed, which the emitter makes at the call, so the block
/// is only read; an address C is given as a value may be kept.
fn handed_to_c(args: &[CArg], value: ValueId) -> Option<Access> {
    let mut found = None;
    for arg in args {
        match arg {
            CArg::Leaf(leaf) if *leaf == value => return Some(Access::Escape),
            CArg::Struct(_, leaves) if leaves.contains(&value) => return Some(Access::Escape),
            CArg::Block(block) if *block == value => found = Some(Access::Read),
            CArg::Leaf(_) | CArg::Struct(..) | CArg::Block(_) => {}
        }
    }
    found
}

/// The values the arguments of a call of a C function use.
fn c_operands(args: &mut [CArg]) -> Vec<&mut ValueId> {
    args.iter_mut()
        .flat_map(|arg| match arg {
            CArg::Leaf(value) | CArg::Block(value) => vec![value],
            CArg::Struct(_, values) => values.iter_mut().collect(),
        })
        .collect()
}

/// What the rules read beside the function.
struct Ask<'a> {
    symbols: &'a Symbols,
    classes: &'a [Vec<Class>],
    roles: &'a [Role],
    layouts: &'a [StructDef],
}

/// A copy of a whole slot: where it is, the two blocks, and what the
/// size says is copied.
struct Whole {
    at: At,
    to: ValueId,
    from: ValueId,
    lay: Lay,
}

/// One change the rules allow: drop the instructions at these places, then
/// put the second value of each pair wherever the first is used.
struct Change {
    drop: Vec<At>,
    renames: Vec<(ValueId, ValueId)>,
}

impl Change {
    /// One change that puts `to` wherever `from` is used.
    fn one(drop: Vec<At>, from: ValueId, to: ValueId) -> Self {
        Change {
            drop,
            renames: vec![(from, to)],
        }
    }

    fn apply(self, function: &mut Function) {
        let renames = self.renames;
        let rename = |value: &mut ValueId| {
            if let Some((_, to)) = renames.iter().find(|(from, _)| *from == *value) {
                *value = *to;
            }
        };
        let mut drop = self.drop;
        drop.sort_unstable();
        drop.dedup();
        for (b, k) in drop.into_iter().rev() {
            if let Some(block) = function.blocks.get_mut(b)
                && k < block.insts.len()
            {
                block.insts.remove(k);
            }
        }
        for block in &mut function.blocks {
            for inst in &mut block.insts {
                for value in operands_mut(&mut inst.op) {
                    rename(value);
                }
            }
            match &mut block.end {
                End::Jump { args, .. } | End::TailCall { args, .. } | End::Return(args) => {
                    args.iter_mut().for_each(rename);
                }
                End::Switch { on, .. } => rename(on),
                End::Unreachable => {}
            }
        }
    }
}

impl Ask<'_> {
    /// The first copy of the function that a rule drops, and how.
    fn find(&self, function: &Function) -> Option<Change> {
        let index = Index::of(function);
        for (b, block) in function.blocks.iter().enumerate() {
            for k in 0..block.insts.len() {
                if let Some(change) = self.onto_itself(function, &index, (b, k)) {
                    return Some(change);
                }
                let Some(copy) = self.copy_at(function, &index, (b, k)) else {
                    continue;
                };
                let found = self
                    .unwritten_slot(function, &index, &copy)
                    .or_else(|| self.unwritten_part(function, &index, &copy))
                    .or_else(|| self.last_use(function, &index, &copy))
                    .or_else(|| self.result_slot(function, &index, &copy));
                if found.is_some() {
                    return found;
                }
            }
        }
        None
    }

    /// A `memcpy` or `memmove` of a block onto itself, which changes nothing: a cell
    /// read and written back once the two are one block.
    fn onto_itself(&self, function: &Function, index: &Index, at: At) -> Option<Change> {
        let inst = function.blocks.get(at.0)?.insts.get(at.1)?;
        let Op::CallSymbol { symbol, args } = &inst.op else {
            return None;
        };
        let [CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(_)] = args.as_slice() else {
            return None;
        };
        let unused = inst
            .results
            .iter()
            .all(|value| index.uses(*value).is_empty());
        let copies = self.symbols.copy.contains(symbol) || self.symbols.moves.contains(symbol);
        (copies && to == from && unused).then(|| Change::one(vec![at], *to, *to))
    }

    /// The `memcpy` or `memmove` at a place, when it copies one whole layout and nothing
    /// reads what it gives back.
    fn copy_at(&self, function: &Function, index: &Index, at: At) -> Option<Whole> {
        let inst = function.blocks.get(at.0)?.insts.get(at.1)?;
        let Op::CallSymbol { symbol, args } = &inst.op else {
            return None;
        };
        if !self.symbols.copy.contains(symbol) && !self.symbols.moves.contains(symbol) {
            return None;
        }
        let [CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(size)] = args.as_slice() else {
            return None;
        };
        if to == from
            || inst
                .results
                .iter()
                .any(|value| !index.uses(*value).is_empty())
        {
            return None;
        }
        let (_, Op::SizeOf(lay)) = index.def(function, *size)? else {
            return None;
        };
        Some(Whole {
            at,
            to: *to,
            from: *from,
            lay: lay.clone(),
        })
    }

    /// The slot a copy fills, when the copy is its first use and the slot
    /// is defined in the same block: every other use then runs after the
    /// copy.
    fn fresh_slot(&self, function: &Function, index: &Index, copy: &Whole) -> Option<At> {
        let (at, Op::Slot(lay)) = index.def(function, copy.to)? else {
            return None;
        };
        let first = index
            .uses(copy.to)
            .iter()
            .all(|used| used.0 != at.0 || used.1 < at.1 || used.1 >= copy.at.1);
        (at.0 == copy.at.0 && at.1 < copy.at.1 && *lay == copy.lay && first).then_some(at)
    }

    /// A slot that nothing writes after the copy into it, from a block that
    /// nothing writes while the slot is used: the slot is that block.
    fn unwritten_slot(&self, function: &Function, index: &Index, copy: &Whole) -> Option<Change> {
        let slot = self.fresh_slot(function, index, copy)?;
        let mut uses = Vec::new();
        self.accesses(function, index, copy.to, &mut uses);
        let unwritten = uses
            .iter()
            .all(|(at, access)| *at == copy.at || matches!(access, Access::Read | Access::None));
        let live: Vec<At> = uses
            .iter()
            .map(|(at, _)| *at)
            .filter(|at| *at != copy.at)
            .collect();
        if !unwritten || !self.fixed_while(function, index, copy, &live) {
            return None;
        }
        Some(Change::one(vec![copy.at, slot], copy.to, copy.from))
    }

    /// A copy into a field of a slot of the frame, reached from the slot
    /// by field addresses alone, that nothing writes after the copy, from
    /// a block that nothing writes while the field is read: the field is
    /// that block. The rest of the slot stays, and every other address
    /// made from the slot stays in a field apart from this one. So the cell
    /// of a record that holds a held array, filled from a held parameter
    /// and only read, reads the array where the parameter holds it.
    fn unwritten_part(&self, function: &Function, index: &Index, copy: &Whole) -> Option<Change> {
        let mut path = Vec::new();
        let mut root = copy.to;
        while let Some((_, Op::FieldAddr { base, of, field })) = index.def(function, root) {
            path.push((*of, *field));
            root = *base;
        }
        path.reverse();
        let (of, field) = *path.last()?;
        let lay = self.field_lay(of, field)?;
        let (slot, Op::Slot(_)) = index.def(function, root)? else {
            return None;
        };
        if *lay != copy.lay || slot.0 != copy.at.0 || slot.1 > copy.at.1 {
            return None;
        }
        let mut aliases = Vec::new();
        if !self.apart(function, index, root, &path, &mut aliases) {
            return None;
        }
        let mut uses = Vec::new();
        for alias in &aliases {
            self.accesses(function, index, *alias, &mut uses);
        }
        let others = || uses.iter().filter(|(at, _)| *at != copy.at);
        // Read only, and after the copy: the slot is in its block, so a
        // use in another block runs after the copy.
        let read = others().all(|(at, access)| {
            matches!(access, Access::Read | Access::None) && (at.0 != copy.at.0 || at.1 > copy.at.1)
        });
        let live: Vec<At> = others().map(|(at, _)| *at).collect();
        if !read || !self.fixed_while(function, index, copy, &live) {
            return None;
        }
        let mut drop = vec![copy.at];
        drop.extend(
            aliases
                .iter()
                .filter_map(|alias| index.def(function, *alias).map(|(at, _)| at)),
        );
        Some(Change {
            drop,
            renames: aliases.iter().map(|alias| (*alias, copy.from)).collect(),
        })
    }

    /// Whether each use of the address `value` is the address of a field,
    /// one along `path`, whose end is pushed on `aliases`, or one apart
    /// from it that stays in its field.
    fn apart(
        &self,
        function: &Function,
        index: &Index,
        value: ValueId,
        path: &[(LayoutId, u32)],
        aliases: &mut Vec<ValueId>,
    ) -> bool {
        let Some(((of, field), rest)) = path.split_first() else {
            aliases.push(value);
            return true;
        };
        for at in index.uses(value) {
            let Some(inst) = function
                .blocks
                .get(at.0)
                .and_then(|block| block.insts.get(at.1))
            else {
                return false;
            };
            let Op::FieldAddr {
                base,
                of: other,
                field: number,
            } = &inst.op
            else {
                return false;
            };
            if base != &value || other != of {
                return false;
            }
            let Some(lay) = self.field_lay(*other, *number) else {
                return false;
            };
            let kept = inst.results.iter().all(|result| match number == field {
                true => self.apart(function, index, *result, rest, aliases),
                false => self.stays_in(function, index, *result, lay),
            });
            if !kept {
                return false;
            }
        }
        true
    }

    /// The layout of a field of a struct.
    fn field_lay(&self, of: LayoutId, field: u32) -> Option<&Lay> {
        self.layouts
            .get(of.index() as usize)?
            .fields
            .get(field as usize)
    }

    /// Whether nothing reaches past the cell of layout `lay` at the address
    /// `value`: each use loads from it or stores to it, copies or fills the
    /// whole cell, or makes the address of a field or of an element in
    /// bounds, which the same holds of.
    fn stays_in(&self, function: &Function, index: &Index, value: ValueId, lay: &Lay) -> bool {
        index.uses(value).iter().all(|at| {
            let Some(inst) = function
                .blocks
                .get(at.0)
                .and_then(|block| block.insts.get(at.1))
            else {
                return false;
            };
            let derived = |lay: &Lay| {
                inst.results
                    .iter()
                    .all(|result| self.stays_in(function, index, *result, lay))
            };
            match &inst.op {
                Op::FieldAddr { base, of, field } => {
                    *base == value && self.field_lay(*of, *field).is_some_and(derived)
                }
                Op::ElemAddr {
                    base,
                    of,
                    index: at_index,
                    in_bounds: true,
                } => *base == value && *at_index != value && derived(of),
                Op::Load { .. } => true,
                Op::Store {
                    to, value: written, ..
                } => *to == value && *written != value,
                Op::CallSymbol { symbol, args } => {
                    let copies =
                        self.symbols.copy.contains(symbol) || self.symbols.moves.contains(symbol);
                    let fills = self.symbols.fill.contains(symbol);
                    let [CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(size)] = args.as_slice()
                    else {
                        return false;
                    };
                    let whole = matches!(
                        index.def(function, *size),
                        Some((_, Op::SizeOf(copied))) if copied == lay
                    );
                    let unused = inst
                        .results
                        .iter()
                        .all(|result| index.uses(*result).is_empty());
                    let placed = match (copies, fills) {
                        (true, _) => *size != value && (*to == value) != (*from == value),
                        (false, true) => *to == value && *from != value && *size != value,
                        (false, false) => false,
                    };
                    whole && unused && placed
                }
                _ => false,
            }
        })
    }

    /// Whether nothing writes the block at an address between a place and
    /// the last of the places `live`: it is static data, or a held
    /// parameter, the cell of a binder given back in place or a slot of the
    /// frame that no write in between touches. The cell and the slot are
    /// never handed on, so no other function writes them later.
    ///
    /// A copy of the slot back onto the block is no such write: it writes
    /// what the block holds already.
    fn fixed_while(&self, function: &Function, index: &Index, copy: &Whole, live: &[At]) -> bool {
        let mut root = copy.from;
        while let Some((_, op)) = index.def(function, root) {
            match op {
                Op::FieldAddr { base, .. }
                | Op::ElemAddr { base, .. }
                | Op::Offset { base, .. } => {
                    root = *base;
                }
                _ => break,
            }
        }
        let mut uses = Vec::new();
        self.accesses(function, index, root, &mut uses);
        let after = index.after(copy.at);
        let back = |at: At| {
            self.copy_at(function, index, at)
                .is_some_and(|other| other.to == copy.from && other.from == copy.to)
        };
        // A write after the copy that a use of the slot may follow before
        // the copy runs again and makes the slot anew.
        let unwritten = !uses.iter().any(|(at, access)| {
            *access == Access::Write && after(*at) && !back(*at) && {
                let later = index.after_until(*at, copy.at);
                live.iter().any(|used| *used == *at || later(*used))
            }
        });
        let kept = uses.iter().all(|(_, access)| *access != Access::Escape);
        match index.def(function, root) {
            Some((_, Op::ConstData(_))) => true,
            Some((_, Op::Slot(_))) => unwritten && kept,
            Some(_) => false,
            None => {
                let role = entry_params(function)
                    .iter()
                    .position(|param| *param == root)
                    .and_then(|place| self.roles.get(place));
                match role {
                    Some(Role::Held) => unwritten,
                    Some(Role::InPlace) => unwritten && kept,
                    _ => false,
                }
            }
        }
    }

    /// A copy that is the last use of a slot of the frame: the slot it
    /// fills is that slot, since nothing reads or writes the first after.
    fn last_use(&self, function: &Function, index: &Index, copy: &Whole) -> Option<Change> {
        let slot = self.fresh_slot(function, index, copy)?;
        let (_, Op::Slot(lay)) = index.def(function, copy.from)? else {
            return None;
        };
        if *lay != copy.lay {
            return None;
        }
        let after = index.after(copy.at);
        if after(copy.at) {
            return None;
        }
        let mut uses = Vec::new();
        self.accesses(function, index, copy.from, &mut uses);
        let dead = uses
            .iter()
            .all(|(at, access)| *access != Access::Escape && (*at == copy.at || !after(*at)));
        dead.then(|| Change::one(vec![copy.at, slot], copy.to, copy.from))
    }

    /// The copies of one slot of the frame into the slot the caller passed
    /// for the result: the slot is the caller's. The caller's slot is used
    /// for nothing else, and nothing uses the slot after a copy.
    fn result_slot(&self, function: &Function, index: &Index, copy: &Whole) -> Option<Change> {
        let params = entry_params(function);
        let place = params.iter().position(|param| *param == copy.to)?;
        if self.roles.get(place) != Some(&Role::Out) {
            return None;
        }
        let (slot, Op::Slot(lay)) = index.def(function, copy.from)? else {
            return None;
        };
        if *lay != copy.lay {
            return None;
        }
        // Every use of the caller's slot is such a copy of this slot.
        let mut copies = Vec::new();
        for at in index.uses(copy.to) {
            let one = self.copy_at(function, index, *at)?;
            if one.to != copy.to || one.from != copy.from || one.lay != copy.lay {
                return None;
            }
            copies.push(at);
        }
        let mut uses = Vec::new();
        self.accesses(function, index, copy.from, &mut uses);
        for at in &copies {
            let after = index.after(**at);
            let clear = uses.iter().all(|(used, access)| {
                *access != Access::Escape && (copies.contains(&used) || !after(*used))
            });
            if !clear {
                return None;
            }
        }
        let mut drop: Vec<At> = copies.into_iter().copied().collect();
        drop.push(slot);
        Some(Change::one(drop, copy.from, copy.to))
    }

    /// What each use of an address does with it, an address made from it
    /// followed: the address of a field or an element, one at an offset,
    /// and what a copy into it gives back.
    fn accesses(
        &self,
        function: &Function,
        index: &Index,
        value: ValueId,
        out: &mut Vec<(At, Access)>,
    ) {
        for &at in index.uses(value) {
            let Some(block) = function.blocks.get(at.0) else {
                continue;
            };
            let Some(inst) = block.insts.get(at.1) else {
                // A block's end hands the address on.
                out.push((at, Access::Escape));
                continue;
            };
            let derived = |out: &mut Vec<(At, Access)>| {
                for result in &inst.results {
                    self.accesses(function, index, *result, out);
                }
            };
            match &inst.op {
                Op::FieldAddr { base, .. } if *base == value => derived(out),
                Op::ElemAddr {
                    base,
                    index: at_index,
                    ..
                } if *base == value && *at_index != value => {
                    derived(out);
                }
                Op::Offset { base, by } if *base == value && *by != value => derived(out),
                Op::Load { .. } | Op::AtomicLoad { .. } => out.push((at, Access::Read)),
                Op::Store {
                    to, value: written, ..
                }
                | Op::AtomicStore {
                    to, value: written, ..
                } => out.push((
                    at,
                    match *written == value {
                        true => Access::Escape,
                        false if *to == value => Access::Write,
                        false => Access::Escape,
                    },
                )),
                Op::AtomicExchange {
                    at: cell,
                    expected,
                    desired,
                    ..
                } => out.push((
                    at,
                    match *cell == value && *expected != value && *desired != value {
                        true => Access::Write,
                        false => Access::Escape,
                    },
                )),
                Op::AtomicRmw { at: cell, by, .. } => {
                    out.push((
                        at,
                        match *cell == value && *by != value {
                            true => Access::Write,
                            false => Access::Escape,
                        },
                    ));
                }
                Op::Address { .. }
                | Op::Equal { .. }
                | Op::Unequal { .. }
                | Op::IntCompare { .. } => {
                    out.push((at, Access::None));
                }
                Op::CallSymbol { symbol, args } => {
                    let leaves: Vec<Option<ValueId>> = args
                        .iter()
                        .map(|arg| match arg {
                            CArg::Leaf(leaf) => Some(*leaf),
                            CArg::Struct(..) | CArg::Block(_) => None,
                        })
                        .collect();
                    let copies =
                        self.symbols.copy.contains(symbol) || self.symbols.moves.contains(symbol);
                    let fills = self.symbols.fill.contains(symbol);
                    if !(copies || fills) || leaves.len() != 3 {
                        out.extend(handed_to_c(args, value).map(|access| (at, access)));
                        continue;
                    }
                    for (place, leaf) in leaves.iter().enumerate() {
                        if *leaf != Some(value) {
                            continue;
                        }
                        match (place, copies) {
                            (0, _) => {
                                out.push((at, Access::Write));
                                derived(out);
                            }
                            (1, true) => out.push((at, Access::Read)),
                            _ => out.push((at, Access::Escape)),
                        }
                    }
                }
                // C writes its result where it is told, and keeps nothing.
                Op::CallSymbolInto { args, into, .. } => {
                    if *into == value {
                        out.push((at, Access::Write));
                    }
                    out.extend(handed_to_c(args, value).map(|access| (at, access)));
                }
                Op::Call { func, args } => {
                    let classes = self.classes.get(func.index() as usize);
                    for (place, arg) in args.iter().enumerate() {
                        if *arg != value {
                            continue;
                        }
                        let class = classes.and_then(|all| all.get(place)).copied();
                        out.push((
                            at,
                            match class {
                                Some(Class { escapes: true, .. }) | None => Access::Escape,
                                Some(Class { writes: true, .. }) => Access::Write,
                                Some(_) => Access::Read,
                            },
                        ));
                    }
                }
                _ => out.push((at, Access::Escape)),
            }
        }
    }
}
