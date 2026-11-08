//! The allocators of `memory.lus` in the checker's memory (`lang.md` 2.15).
//! `allocate` and `allocate_array` make a cell, or the cells of an array, empty,
//! and give its address, the access to it and its `Allocation`: three symbols.
//! The `Allocation` ends the cell, as a frame mark ends the cell of a local, so
//! `deallocate` and `deallocate_array` end the cell their `Allocation` made. `resize_array`
//! ends the array its `Allocation` made and makes one of the new count, with the
//! cells kept and the ones added empty. The `Heap` they take and give back
//! is the token it was. An allocation never fails here: the bound on the
//! memory is a limit of the compiler, not a `.None` or an `.Error`.

use lus_core::ids::{GlobalId, Origin};
use lus_core::library::Known;
use lus_core::store::Terms;

use super::{Control, Machine, Next, address, discard};
use crate::eval::{self, apart};
use crate::memory::{Content, Fault};
use crate::value::few;
use crate::value::{Value, ValueKind};
use crate::{Refusal, Why};

/// Which allocator a call is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Call {
    /// `allocate(T, state)`.
    Alloc,
    /// `allocate_array(T, state, count)`.
    AllocArray,
    /// `free(T, state, at, access, allocation)`.
    Free,
    /// `deallocate_array(T, n, state, at, access, allocation)`.
    FreeArray,
    /// `resize_array(T, n, state, at, cells, count, spare, access, allocation)`.
    Resize,
}

impl<S: Terms> Machine<'_, '_, '_, S> {
    /// Which allocator `id` is, if one.
    fn allocator(&self, id: GlobalId) -> Option<Call> {
        let signature = self.kernel.signature;
        let table = [
            (Known::MemoryAllocate, Call::Alloc),
            (Known::MemoryAllocateArray, Call::AllocArray),
            (Known::MemoryDeallocate, Call::Free),
            (Known::MemoryDeallocateArray, Call::FreeArray),
        ];
        if signature.builtins().global(Known::MemoryResizeArray) == Some(id) {
            return Some(Call::Resize);
        }
        table
            .iter()
            .find(|(known, _)| signature.builtins().global(*known) == Some(id))
            .map(|&(_, call)| call)
    }

    /// A call of an allocator of `memory.lus` in this memory. `None` when
    /// `id` is none of them.
    ///
    /// # Cost
    ///
    /// A scan of the five allocators. `allocate` and `allocate_array` cost one step, three
    /// tokens and one [`crate::memory::Memory::open`], and for an array one [`crate::memory::Memory::put`] of
    /// `count` empty cells (at most `MAX_SLOTS`). `deallocate` and `deallocate_array` close the
    /// cell and collect what it held: linear in its nodes. `resize_array` closes the
    /// old array, counts `count` steps, drops the cells past the new end, and puts
    /// `count` cells: linear in the larger of the two lengths. Each ends by reading
    /// the result type of the extern once ([`crate::eval::open`] and
    /// [`crate::eval::whnf`]) to name `.Some` or `.Ok`.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::run_memory`, the allocators of the memory
    /// library on the checker's memory, `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// [`Machine::call_global`].
    pub(super) fn heap_call(
        &mut self,
        id: GlobalId,
        args: &[Value],
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let Some(call) = self.allocator(id) else {
            return Ok(None);
        };
        let arity = match call {
            Call::Alloc => 4,
            Call::AllocArray => 5,
            Call::Free => 6,
            Call::FreeArray => 7,
            Call::Resize => 11,
        };
        if args.len() != arity {
            return Err(self.kernel.refuse(at, Why::Arity));
        }
        match call {
            Call::Alloc => self.allocate(id, args, None, at).map(Some),
            Call::AllocArray => {
                let ValueKind::Integer(_, count) = args[3].kind() else {
                    return Ok(Some(Next::Stuck(self.waiting(id, args.to_vec()))));
                };
                self.allocate(id, args, Some(*count), at).map(Some)
            }
            Call::Resize => self.resize(id, args, at).map(Some),
            Call::Free | Call::FreeArray => {
                let (state, alloc) = match call {
                    Call::Free => (&args[2], &args[5]),
                    _ => (&args[3], &args[6]),
                };
                let Some(mark) = address(alloc) else {
                    return Ok(Some(Next::Stuck(self.waiting(id, args.to_vec()))));
                };
                match self.memory.close(mark) {
                    Ok(content) => {
                        self.tick()?;
                        let mut held = Vec::new();
                        content.values_into(&mut held);
                        discard(held);
                        let given = Value::new(ValueKind::Tuple(few![state.clone()]));
                        Ok(Some(Next::Go(Control::Return(given))))
                    }
                    Err(Fault::Limit) => Err(self.kernel.refuse(at, Why::Limit)),
                    Err(Fault::Wrong) => Ok(Some(Next::Stuck(self.waiting(id, args.to_vec())))),
                }
            }
        }
    }

    /// A new cell, or the `count` cells of an array, and what `allocate` or
    /// `allocate_array` gives of it: the `Heap` back, and `.Some` of the
    /// address, the access and the `Allocation`.
    fn allocate(
        &mut self,
        id: GlobalId,
        args: &[Value],
        count: Option<u64>,
        at: Origin,
    ) -> Result<Next, Refusal> {
        self.tick()?;
        let place = eval::new_value(self.kernel, at)?;
        let access = eval::new_value(self.kernel, at)?;
        let alloc = eval::new_value(self.kernel, at)?;
        let (Some(cell), Some(mark)) = (address(&place), address(&alloc)) else {
            return Err(self.malformed(at));
        };
        let opened = self.memory.open(cell, mark).and_then(|()| match count {
            None => Ok(()),
            Some(count) => {
                let count = usize::try_from(count).map_err(|_| Fault::Limit)?;
                if u64::try_from(count).unwrap_or(u64::MAX) > crate::memory::MAX_SLOTS {
                    return Err(Fault::Limit);
                }
                let cells = Content::Array(vec![Content::Empty; count]);
                self.memory.put(cell, cells).map(|_| ())
            }
        });
        match opened {
            Ok(()) => {}
            Err(Fault::Limit) => return Err(self.kernel.refuse(at, Why::Limit)),
            Err(Fault::Wrong) => return Err(self.malformed(at)),
        }
        let made = self.some(id, args, vec![place, access, alloc], at)?;
        let given = Value::new(ValueKind::Tuple(few![args[2].clone(), made]));
        Ok(Next::Go(Control::Return(given)))
    }

    /// `resize_array`: the array its `Allocation` made ends, and a new one of
    /// `count` cells holds the first of its cells, the ones past its end
    /// empty. It gives the `Heap` back and `.Ok` of the new address, access
    /// and `Allocation`.
    fn resize(&mut self, id: GlobalId, args: &[Value], at: Origin) -> Result<Next, Refusal> {
        let stuck = |machine: &Self| Ok(Next::Stuck(machine.waiting(id, args.to_vec())));
        let ValueKind::Integer(_, count) = args[6].kind() else {
            return stuck(self);
        };
        let count = *count;
        let Some(mark) = address(&args[9]) else {
            return stuck(self);
        };
        if count > crate::memory::MAX_SLOTS {
            return Err(self.kernel.refuse(at, Why::Limit));
        }
        let Ok(wanted) = usize::try_from(count) else {
            return Err(self.kernel.refuse(at, Why::Limit));
        };
        let old = match self.memory.close(mark) {
            Ok(old) => old,
            Err(Fault::Limit) => return Err(self.kernel.refuse(at, Why::Limit)),
            Err(Fault::Wrong) => return stuck(self),
        };
        self.tick()?;
        self.spend(count)?;
        let mut cells = match old {
            Content::Array(cells) => cells,
            Content::Empty => Vec::new(),
            other => {
                let mut held = Vec::new();
                other.values_into(&mut held);
                discard(held);
                return Ok(Next::Stuck(super::Stuck::Other));
            }
        };
        let dropped: Vec<Content> = cells.drain(wanted.min(cells.len())..).collect();
        let mut held = Vec::new();
        for cell in dropped {
            cell.values_into(&mut held);
        }
        discard(held);
        cells.resize(wanted, Content::Empty);
        let place = eval::new_value(self.kernel, at)?;
        let access = eval::new_value(self.kernel, at)?;
        let alloc = eval::new_value(self.kernel, at)?;
        let (Some(cell), Some(made_mark)) = (address(&place), address(&alloc)) else {
            return Err(self.malformed(at));
        };
        let opened = self
            .memory
            .open(cell, made_mark)
            .and_then(|()| self.memory.put(cell, Content::Array(cells)).map(|_| ()));
        match opened {
            Ok(()) => {}
            Err(Fault::Limit) => return Err(self.kernel.refuse(at, Why::Limit)),
            Err(Fault::Wrong) => return Err(self.malformed(at)),
        }
        let made = self.first_of(id, args, 3, vec![place, access, alloc], at)?;
        let given = Value::new(ValueKind::Tuple(few![args[3].clone(), made]));
        Ok(Next::Go(Control::Return(given)))
    }

    /// `.Some` of the tuple of `parts`, at the type the result of `id` on
    /// `arguments` gives the field `made`.
    fn some(
        &mut self,
        id: GlobalId,
        args: &[Value],
        parts: Vec<Value>,
        at: Origin,
    ) -> Result<Value, Refusal> {
        self.first_of(id, args, 2, parts, at)
    }

    /// The first constructor of one field of the type the result of `id` on
    /// `arguments` gives the field `made`, after the `Heap` that is the argument
    /// at `state`, given the tuple of `parts`: `.Some` of an `Option`, `.Ok`
    /// of a `Result`.
    fn first_of(
        &mut self,
        id: GlobalId,
        args: &[Value],
        state: usize,
        parts: Vec<Value>,
        at: Origin,
    ) -> Result<Value, Refusal> {
        let ty = self.global_type(id)?;
        let ValueKind::Pi(_, closure, _) = ty.kind() else {
            return Err(self.malformed(at));
        };
        let made = apart(self.kernel, |kernel| {
            let result = eval::open(kernel, closure, args, at)?;
            let result = eval::whnf(kernel, &result)?;
            let ValueKind::TupleTy(telescope, _) = result.kind() else {
                return Ok(None);
            };
            let list = eval::binders(kernel, telescope, at)?;
            let Some(made) = list.get(1) else {
                return Ok(None);
            };
            let made = eval::binder_type(kernel, telescope, made, &[args[state].clone()])?;
            eval::whnf(kernel, &made).map(Some)
        })?;
        let Some(made) = made else {
            return Err(self.malformed(at));
        };
        let ValueKind::TypeCon(option, option_args, ..) = made.kind() else {
            return Err(self.malformed(at));
        };
        let signature = self.kernel.signature;
        let some = signature.type_con(*option).and_then(|decl| {
            decl.ctors.iter().copied().find(|ctor| {
                signature
                    .ctor(*ctor)
                    .is_some_and(|data| self.kernel.store.telescope_len(data.own_fields) == 1)
            })
        });
        let Some(some) = some else {
            return Err(self.malformed(at));
        };
        let mut fields = option_args.clone();
        fields.push(Value::new(ValueKind::Tuple(parts.into())));
        Ok(Value::new(ValueKind::ctor(some, fields)))
    }
}
