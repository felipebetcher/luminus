//! What the strict evaluator does with memory (`lang.md` 2.10, 2.15): the
//! cell of a local with an address, the arrays `[a, b]` and `[e; n]`, the
//! reads and the writes of `memory.lus`, whole and at an index, the places
//! inside a cell that the address of a field, `index` and `slice` give,
//! `alloca` and `move_array`, and the tokens a tracked function gives.
//!
//! An array that runs is the list of its elements. In a cell it is one cell
//! for each element, so a write at an index changes one of them. A record
//! in a cell is taken apart into its fields where a field is written.

use lus_term::ids::{GlobalId, Lvl, Origin, TermId};
use lus_term::library::Known;
use lus_term::store::Terms;
use lus_term::term::{Form, Range, Term};

use super::{Control, Frame, Kind, Machine, Next, Stuck, address, discard};
use crate::eval::{self, apart};
use crate::memory::{Content, Fault, Head, Parts, Step};
use crate::value::few;
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class};
use num_bigint::BigUint;

/// A field of a record in a cell: how it is held, and what it holds.
type Held = (lus_term::ids::Class, Option<Value>);

/// The fields of `value` when it is a record written out: a constructor
/// given every field, or a tuple.
fn record_fields<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> Option<(Head, Vec<Value>)> {
    match value.kind() {
        ValueKind::Ctor(ctor, args, ..) => {
            let (params, fields) = eval::ctor_shape(kernel, *ctor)?;
            if args.len() != params + fields {
                return None;
            }
            let (head, rest) = args.split_at(params);
            Some((Head::Ctor(*ctor, head.to_vec()), rest.to_vec()))
        }
        ValueKind::Tuple(fields) => Some((Head::Tuple, fields.to_vec())),
        _ => None,
    }
}

/// The items of `value` when it is a list written out.
fn list_items<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> Option<Vec<Value>> {
    let builtins = kernel.signature.builtins();
    let mut items = Vec::new();
    let mut rest = value.clone();
    loop {
        let next = match rest.kind() {
            ValueKind::Ctor(ctor, args, ..)
                if Some(*ctor) == builtins.ctor(Known::PreludeListPrepend) =>
            {
                let [_, item, tail] = args.as_slice() else {
                    return None;
                };
                items.push(item.clone());
                tail.clone()
            }
            ValueKind::Ctor(ctor, ..) if Some(*ctor) == builtins.ctor(Known::PreludeListNil) => {
                return Some(items);
            }
            _ => return None,
        };
        rest = next;
    }
}

/// Where the arguments of a read or a write of `memory.lus` stand.
#[derive(Clone, Copy)]
struct Shape {
    /// The type of what is read or written.
    ty: usize,
    /// The address of the cell, or of the array.
    at: usize,
    /// The length of the array and the index, for a read or a write at an
    /// index.
    index: Option<(usize, usize)>,
    /// The value, for a write.
    value: Option<usize>,
    /// True for a read that moves the value out.
    moves: bool,
}

impl Shape {
    const fn read(ty: usize, at: usize, moves: bool) -> Shape {
        Shape {
            ty,
            at,
            index: None,
            value: None,
            moves,
        }
    }

    const fn write(ty: usize, at: usize, value: usize) -> Shape {
        Shape {
            ty,
            at,
            index: None,
            value: Some(value),
            moves: false,
        }
    }

    const fn at_index(self, len: usize, index: usize) -> Shape {
        Shape {
            index: Some((len, index)),
            ..self
        }
    }
}

impl<S: Terms> Machine<'_, '_, '_, S> {
    /// True when `term` is a call that is no term, or a form of memory that
    /// makes or takes a token: it runs where it is written (rule 6 of
    /// `lang.md` 1.3, 2.15).
    ///
    /// # Cost
    ///
    /// Constant time: two lookups in the store and one in the signature.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::Run::acts`, a call that is no term, `lang.md` 1.3.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`].
    pub(super) fn acts(&self, term: TermId) -> bool {
        let store = self.kernel.store;
        match store.term(term) {
            Some(Term::Form(id)) => store.form(id).is_some_and(Form::acts),
            Some(Term::App(fun, _)) => match store.term(fun) {
                Some(Term::Global(id, ..)) => self.kernel.signature.is_action(id),
                _ => false,
            },
            _ => false,
        }
    }

    /// The empty list of elements of type `elem`.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// [`Machine::resume`], [`Machine::list`].
    pub(super) fn nil(&self, elem: &Value, at: Origin) -> Result<Value, Refusal> {
        match self.kernel.signature.builtins().ctor(Known::PreludeListNil) {
            Some(nil) => Ok(Value::new(ValueKind::ctor(nil, few![elem.clone()]))),
            None => Err(self.malformed(at)),
        }
    }

    /// `item` in front of `list`, a list of elements of type `elem`.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// [`Machine::resume`], [`Machine::list`].
    pub(super) fn cons(
        &self,
        elem: &Value,
        item: Value,
        list: Value,
        at: Origin,
    ) -> Result<Value, Refusal> {
        match self
            .kernel
            .signature
            .builtins()
            .ctor(Known::PreludeListPrepend)
        {
            Some(cons) => Ok(Value::new(ValueKind::ctor(
                cons,
                few![elem.clone(), item, list],
            ))),
            None => Err(self.malformed(at)),
        }
    }

    /// The list of `items`, the first one first.
    fn list(&mut self, elem: &Value, items: Vec<Value>, at: Origin) -> Result<Value, Refusal> {
        self.spend(items.len() as u64)?;
        let mut list = self.nil(elem, at)?;
        for item in items.into_iter().rev() {
            list = self.cons(elem, item, list, at)?;
        }
        Ok(list)
    }

    /// The next element of `[a, b]`, after `done`: each runs, in order. With
    /// none left, the list of them.
    ///
    /// # Cost
    ///
    /// One frame pushed for each element, each element evaluated once. When none is
    /// left the list is built once, with a step counted for each element, so linear
    /// in the number of elements.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`], [`Machine::resume`].
    pub(super) fn next_item(
        &mut self,
        elem: Value,
        done: Vec<Value>,
        items: Range<TermId>,
        env: Env,
    ) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        let Some(&term) = store.terms(items).get(done.len()) else {
            let list = self.list(&elem, done, self.at)?;
            return Ok(Next::Go(Control::Return(list)));
        };
        self.push(Frame::Item {
            elem,
            done,
            items,
            env: env.clone(),
        })?;
        Ok(Next::Go(Control::Eval(term, env)))
    }

    /// A value no other value is: a token.
    fn token(&mut self, at: Origin) -> Result<Value, Refusal> {
        eval::new_value(self.kernel, at)
    }

    /// What a fault of the memory is: its bound is a limit of the kernel, and
    /// anything else stops the run.
    fn fault(&self, fault: Fault, at: Origin) -> Result<Next, Refusal> {
        match fault {
            Fault::Limit => Err(self.kernel.refuse(at, Why::Limit)),
            Fault::Wrong => Ok(Next::Stuck(Stuck::Other)),
        }
    }

    /// The cell of a local (`lang.md` 2.10): its address, the access to it,
    /// and its frame mark, three symbols. The cell is empty.
    ///
    /// # Cost
    ///
    /// Constant time: one step, three tokens and one [`crate::memory::Memory::open`].
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::new_cell`, the cell of a local, `lang.md`
    /// 2.10.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`].
    pub(super) fn cell(&mut self, at: Origin) -> Result<Next, Refusal> {
        self.tick()?;
        let place = self.token(at)?;
        let access = self.token(at)?;
        let frame = self.token(at)?;
        let (Some(cell), Some(mark)) = (address(&place), address(&frame)) else {
            return Err(self.malformed(at));
        };
        if let Err(fault) = self.memory.open(cell, mark) {
            return self.fault(fault, at);
        }
        let parts = vec![place, access, frame];
        Ok(Next::Go(Control::Return(Value::new(ValueKind::Tuple(
            parts.into(),
        )))))
    }

    /// The end of the cell of a local: the cell of that frame mark is gone.
    ///
    /// # Cost
    ///
    /// One step, one lazy evaluation of the mark, one [`crate::memory::Memory::close`], and the
    /// values the cell held are collected and dropped by [`discard`]: linear in the
    /// nodes the cell held.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::end_frame`, the end of the cell of a local,
    /// `lang.md` 2.10.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`].
    pub(super) fn end(&mut self, frame: TermId, env: &Env, at: Origin) -> Result<Next, Refusal> {
        self.tick()?;
        let mark = self.lazy(env, frame)?;
        let Some(mark) = address(&mark) else {
            return Ok(Next::Stuck(self.head(&mark)));
        };
        match self.memory.close(mark) {
            Ok(content) => {
                let mut held = Vec::new();
                content.values_into(&mut held);
                discard(held);
                let done = self.token(at)?;
                Ok(Next::Go(Control::Return(done)))
            }
            Err(fault) => self.fault(fault, at),
        }
    }

    /// The element type of `ty`, when it is an array type.
    fn element(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        Ok(match ty.kind() {
            ValueKind::Array(elem, _) => Some(elem.clone()),
            _ => None,
        })
    }

    /// What a cell of type `ty` holds once `value` is written to it: an
    /// array is one cell for each element. `None` when `value` is no list
    /// where an array is asked.
    fn content(&mut self, ty: &Value, value: &Value) -> Result<Option<Content>, Refusal> {
        // A cell of a some-type holds its value.
        if let Some((telescope, last)) = self.some_type(ty)? {
            let ValueKind::Tuple(fields) = value.kind() else {
                return Ok(None);
            };
            let (Some(inner), Some(before)) = (fields.get(last), fields.get(..last)) else {
                return Ok(None);
            };
            let inner_ty = self.value_type(&telescope, last, before)?;
            let at = self.at;
            eval::enter(self.kernel, at)?;
            let held = self.content(&inner_ty, inner);
            eval::leave(self.kernel);
            return held;
        }
        let Some(elem) = self.element(ty)? else {
            return Ok(Some(Content::Value(value.clone())));
        };
        let nested = self.element(&elem)?.is_some();
        let builtins = self.kernel.signature.builtins();
        let (nil, cons) = (
            builtins.ctor(Known::PreludeListNil),
            builtins.ctor(Known::PreludeListPrepend),
        );
        let mut cells = Vec::new();
        let mut rest = value.clone();
        loop {
            let next = match rest.kind() {
                ValueKind::Ctor(ctor, args, ..) if Some(*ctor) == cons => {
                    let [_, item, tail] = args.as_slice() else {
                        return Ok(None);
                    };
                    self.tick()?;
                    if nested {
                        let at = self.at;
                        eval::enter(self.kernel, at)?;
                        let inner = self.content(&elem, item);
                        eval::leave(self.kernel);
                        match inner? {
                            Some(inner) => cells.push(inner),
                            None => return Ok(None),
                        }
                    } else {
                        cells.push(Content::Value(item.clone()));
                    }
                    tail.clone()
                }
                ValueKind::Ctor(ctor, ..) if Some(*ctor) == nil => break,
                _ => return Ok(None),
            };
            rest = next;
        }
        Ok(Some(Content::Array(cells)))
    }

    /// The value a read at the type `ty` gives of `content`. `None` when a
    /// cell of it holds nothing.
    fn load(&mut self, ty: &Value, content: &Content) -> Result<Option<Value>, Refusal> {
        // A some-type is read as its value, with its parameters left out,
        // which are erased.
        if let Some((telescope, last)) = self.some_type(ty)? {
            let at = self.at;
            let mut fields = Vec::with_capacity(last + 1);
            for _ in 0..last {
                fields.push(self.token(at)?);
            }
            let inner_ty = self.value_type(&telescope, last, &fields)?;
            eval::enter(self.kernel, at)?;
            let inner = self.load(&inner_ty, content);
            eval::leave(self.kernel);
            let Some(inner) = inner? else {
                return Ok(None);
            };
            fields.push(inner);
            return Ok(Some(Value::new(ValueKind::Tuple(fields.into()))));
        }
        let cells = match content {
            Content::Empty => return Ok(None),
            Content::Value(value) => return Ok(Some(value.clone())),
            Content::Bytes(items, was) => return self.read_bytes((ty, ty), items, was.as_ref()),
            Content::Array(cells) => cells,
            Content::Record(head, fields) => return self.load_record(ty, head, fields),
        };
        let Some(elem) = self.element(ty)? else {
            return Ok(None);
        };
        let at = self.at;
        let mut items = Vec::with_capacity(cells.len());
        for cell in cells {
            eval::enter(self.kernel, at)?;
            let item = self.load(&elem, cell);
            eval::leave(self.kernel);
            match item? {
                Some(item) => items.push(item),
                None => return Ok(None),
            }
        }
        self.list(&elem, items, at).map(Some)
    }

    /// The value a read at the type `ty` gives of a record taken apart into
    /// `fields`: its constructor, with the parameters of its type, given the
    /// value of each field. `None` when a field holds nothing.
    fn load_record(
        &mut self,
        ty: &Value,
        head: &Head,
        fields: &[Content],
    ) -> Result<Option<Value>, Refusal> {
        let at = self.at;
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        let (made, telescope, mut values) = match (head, ty.kind()) {
            (Head::Tuple | Head::Unknown, ValueKind::TupleTy(telescope, _)) => {
                (None, telescope.clone(), Vec::new())
            }
            (Head::Ctor(..) | Head::Unknown, ValueKind::TypeCon(id, args, ..)) => {
                let signature = self.kernel.signature;
                let store = self.kernel.store;
                let Some(decl) = signature.type_con(*id) else {
                    return Err(self.malformed(at));
                };
                let count = store.telescope_len(decl.own_params) as usize;
                let (ctor, params) = match head {
                    Head::Ctor(ctor, params) => (*ctor, params.clone()),
                    _ => match (decl.ctors.as_slice(), args.get(..count)) {
                        (&[only], Some(params)) => (only, params.to_vec()),
                        _ => return Ok(None),
                    },
                };
                let Some(fields) = signature.ctor(ctor).map(|data| data.own_fields) else {
                    return Err(self.malformed(at));
                };
                let telescope = Telescope::of_term(Env::new().extend(&params), fields);
                (Some(ctor), telescope, params)
            }
            _ => return Ok(None),
        };
        let first = values.len();
        let list = eval::binders(self.kernel, &telescope, at)?;
        for (number, binder) in list.iter().enumerate() {
            let before = values.get(first..).unwrap_or(&[]).to_vec();
            let field_ty = apart(self.kernel, |kernel| {
                eval::binder_type(kernel, &telescope, binder, &before)
            })?;
            let field = fields.get(number).unwrap_or(&Content::Empty);
            // An erased field has no cell, and its value is never read.
            if matches!(field, Content::Empty)
                && self.erased(binder.written, binder.ty, &field_ty)?
            {
                values.push(self.token(at)?);
                continue;
            }
            eval::enter(self.kernel, at)?;
            let value = self.load(&field_ty, field);
            eval::leave(self.kernel);
            match value? {
                Some(value) => values.push(value),
                None => return Ok(None),
            }
        }
        Ok(Some(match made {
            Some(ctor) => Value::new(ValueKind::ctor(ctor, values.into())),
            None => Value::new(ValueKind::Tuple(values.into())),
        }))
    }

    /// The number of the value of `ty`, and its type at `before`, the
    /// fields before it, when `ty` is a some-type (`lang.md` 2.3): the
    /// tuple type of parameters left out, erased, and of a value. A cell of
    /// one holds that value, and the parameters are read off its type.
    fn some_type(&mut self, ty: &Value) -> Result<Option<(Telescope, usize)>, Refusal> {
        let at = self.at;
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(None);
        };
        if !crate::forms::is_some_type(self.kernel, telescope)? {
            return Ok(None);
        }
        let count = eval::binders(self.kernel, telescope, at)?.len();
        Ok(count.checked_sub(1).map(|last| (telescope.clone(), last)))
    }

    /// The type of the value of the some-type of `telescope`, the field
    /// `last`, after the parameters left out `before`.
    fn value_type(
        &mut self,
        telescope: &Telescope,
        last: usize,
        before: &[Value],
    ) -> Result<Value, Refusal> {
        let at = self.at;
        let list = eval::binders(self.kernel, telescope, at)?;
        let Some(binder) = list.get(last) else {
            return Err(self.malformed(at));
        };
        apart(self.kernel, |kernel| {
            eval::binder_type(kernel, telescope, binder, before)
        })
    }

    /// The cell and the path inside it of the address `value`: a symbol the
    /// memory made, a place `index` or `slice` gave, or the address of a
    /// field of one (`lang.md` 2.10, 2.15). `None` for any other value.
    ///
    /// # Cost
    ///
    /// Follows the chain of field addresses, one step for each, and clones the path
    /// kept for a place: linear in the depth of the address.
    ///
    /// # Called by
    ///
    /// [`Machine::memory_call`], [`Machine::place_call`],
    /// [`Machine::cut_record`].
    pub(super) fn place_of(&self, value: &Value) -> Option<(Lvl, Vec<Step>)> {
        match value.kind() {
            // The field of a constructor in a cell is that field of the
            // value the cell holds: only an access cut at that constructor
            // reaches it (`lang.md` 2.10).
            ValueKind::FieldAt(base, field) | ValueKind::ArmAt(base, _, field) => {
                let (cell, mut path) = self.place_of(base)?;
                path.push(Step::Field(usize::try_from(*field).ok()?));
                Some((cell, path))
            }
            _ => {
                let symbol = address(value)?;
                Some(
                    self.places
                        .get(&symbol)
                        .cloned()
                        .unwrap_or((symbol, Vec::new())),
                )
            }
        }
    }

    /// The number of cells of the array at `path` inside the cell at
    /// `cell`, whose length the program gives as `count`: the number `count`
    /// is, or the number of cells the array holds already where `count` is an
    /// erased value the run did not compute, as a parameter of a some-type
    /// left out. `None` when neither says.
    fn length(&mut self, len: &Value, cell: Lvl, path: &[Step]) -> Result<Option<u64>, Refusal> {
        let len = apart(self.kernel, |kernel| eval::closed_number(kernel, len))?;
        if let Some(len) = len {
            // An array no word counts is past the bound on the memory.
            return Ok(Some(u64::try_from(len).unwrap_or(u64::MAX)));
        }
        let kernel: &Kernel<'_, S> = self.kernel;
        Ok(match self.get_place(cell, path) {
            Ok(Content::Array(cells)) => Some(cells.len() as u64),
            Ok(Content::Value(value)) => list_items(kernel, &value).map(|items| items.len() as u64),
            _ => None,
        })
    }

    /// What the place at `path` inside the cell at `cell` holds.
    fn get_place(&self, cell: Lvl, path: &[Step]) -> Result<Content, Fault> {
        let kernel: &Kernel<'_, S> = self.kernel;
        let fields = |value: &Value| record_fields(kernel, value);
        let items = |value: &Value| list_items(kernel, value);
        let parts = Parts {
            fields: &fields,
            items: &items,
        };
        self.memory.get_place(cell, path, &parts)
    }

    /// Puts `content` at the place at `path` inside the cell at `cell`, and
    /// gives what it held.
    fn put_place(&mut self, cell: Lvl, path: &[Step], content: Content) -> Result<Content, Fault> {
        let kernel: &Kernel<'_, S> = self.kernel;
        let fields = |value: &Value| record_fields(kernel, value);
        let items = |value: &Value| list_items(kernel, value);
        let parts = Parts {
            fields: &fields,
            items: &items,
        };
        self.memory.put_place(cell, path, content, &parts)
    }

    /// Where the arguments of `id` stand, when it is a read or a write of
    /// `memory.lus` (`lang.md` 2.10).
    fn shape(&self, id: GlobalId) -> Option<Shape> {
        let builtins = self.kernel.signature.builtins();
        let id = Some(id);
        let shape = if id == builtins.global(Known::MemoryRead) {
            Shape::read(0, 1, false)
        } else if id == builtins.global(Known::MemoryMoveOut) {
            Shape::read(0, 1, true)
        } else if id == builtins.global(Known::MemoryWrite) {
            Shape::write(0, 1, 3)
        } else if id == builtins.global(Known::MemoryReadAt) {
            Shape::read(0, 2, false).at_index(1, 5)
        } else if id == builtins.global(Known::MemoryMoveOutAt) {
            Shape::read(0, 2, true).at_index(1, 4)
        } else if id == builtins.global(Known::MemoryWriteAt) {
            Shape::write(0, 2, 8).at_index(1, 4)
        } else {
            return None;
        };
        Some(shape)
    }

    /// A read or a write of `memory.lus` at a cell of this memory: one load
    /// or one store, and the tokens it gives. `None` when `id` is none of
    /// them. At an address that is no cell of this memory the call is stuck
    /// at its extern.
    ///
    /// # Cost
    ///
    /// One step. A read clones the whole content of the cell ([`crate::memory::Memory::get_place`])
    /// and rebuilds the value read from it, so it costs the size of the cell and of
    /// the value; a write turns the value into contents, one cell for each element of
    /// a list, and puts them ([`crate::memory::Memory::put_place`]), which walks the slots of what it
    /// replaces and of what it puts. The length of an array is read by
    /// [`crate::eval::closed_number`], and by another clone of the cell when that
    /// fails. So a loop that reads each of the `n` cells of an array by index costs
    /// the square of `n`.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::run_memory`, the reads and writes of the
    /// memory library on the checker's memory, `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// [`Machine::call_global`].
    pub(super) fn memory_call(
        &mut self,
        id: GlobalId,
        args: &[Value],
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let Some(shape) = self.shape(id) else {
            return Ok(None);
        };
        let stuck = |machine: &Self| Ok(Some(Next::Stuck(machine.waiting(id, args.to_vec()))));
        let (Some(ty), Some(place)) = (args.get(shape.ty), args.get(shape.at)) else {
            return Err(self.kernel.refuse(at, Why::Arity));
        };
        let Some((cell, mut path)) = self.place_of(place) else {
            return stuck(self);
        };
        let index = match shape.index {
            None => None,
            Some((len, index)) => {
                let (Some(len), Some(index)) = (args.get(len), args.get(index)) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                let index = match index.kind() {
                    ValueKind::Integer(_, index) => *index,
                    _ => return stuck(self),
                };
                let Some(len) = self.length(len, cell, &path)? else {
                    return stuck(self);
                };
                Some((len, index))
            }
        };
        if let Some((len, index)) = index {
            path.push(Step::Index { index, len });
        }
        let Some((path, view)) = self.through_views(cell, &path, at)? else {
            return stuck(self);
        };
        self.tick()?;
        if let Some((from, to)) = view {
            return self.view_call(id, (cell, &path), (&from, &to), (args, shape), at);
        }
        let done = match shape.value {
            Some(value) => {
                let Some(value) = args.get(value) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                let Some(content) = self.content(ty, value)? else {
                    return Ok(Some(Next::Stuck(self.head(value))));
                };
                match self.put_place(cell, &path, content) {
                    Ok(old) => {
                        let mut held = Vec::new();
                        old.values_into(&mut held);
                        discard(held);
                    }
                    Err(fault) => return self.fault(fault, at).map(Some),
                }
                // The access to the cell, with the value in its content.
                vec![self.token(at)?]
            }
            None => {
                let content = match self.get_place(cell, &path) {
                    Ok(content) => content,
                    Err(fault) => return self.fault(fault, at).map(Some),
                };
                let Some(got) = self.load(ty, &content)? else {
                    return Ok(Some(Next::Stuck(Stuck::Other)));
                };
                let access = if shape.moves {
                    if let Err(fault) = self.put_place(cell, &path, Content::Empty) {
                        return self.fault(fault, at).map(Some);
                    }
                    self.token(at)?
                } else {
                    // A read that copies gives the access back as it was.
                    match args.last() {
                        Some(access) => access.clone(),
                        None => return Err(self.kernel.refuse(at, Why::Arity)),
                    }
                };
                // The value, the equation between it and the content, and
                // the access.
                vec![got, self.token(at)?, access]
            }
        };
        Ok(Some(Next::Go(Control::Return(Value::new(
            ValueKind::Tuple(done.into()),
        )))))
    }

    /// A call of `index`, `slice`, `alloca` or `move_array` of `memory.lus`
    /// in this memory (`lang.md` 2.15). `index` and `slice` give a place
    /// inside the array at their address, the cell at an index or a range
    /// of it, which reads and writes then reach. `alloca` makes an array of
    /// the run, and `move_array` moves the cells of one array into another,
    /// which it leaves empty. `None` when `id` is none of them.
    ///
    /// # Cost
    ///
    /// `index` and `slice` cost one step and two tokens, and add one entry to the
    /// table of places of the run, which is never emptied, so a loop that calls
    /// `index` `n` times holds `n` entries; the length of the array may clone the
    /// cell. `alloca` makes `count` empty cells at once, at most `MAX_SLOTS`
    /// ([`crate::memory::MAX_SLOTS`]). `move_array` counts `count` steps, clones the
    /// source ([`crate::memory::Memory::get_place`]), and puts two arrays of `count` cells, each walking
    /// the slots of what it replaces: linear in `count`.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::run_memory`, the places, the stack arrays and
    /// the moves of the memory library on the checker's memory, `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// [`Machine::call_global`].
    pub(super) fn place_call(
        &mut self,
        id: GlobalId,
        args: &[Value],
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let id = Some(id);
        let stuck = |machine: &Self| {
            let Some(id) = id else {
                return Ok(Some(Next::Stuck(Stuck::Other)));
            };
            Ok(Some(Next::Stuck(machine.waiting(id, args.to_vec()))))
        };
        let word = |value: &Value| match value.kind() {
            ValueKind::Integer(_, number) => Some(*number),
            _ => None,
        };
        if id == builtins.global(Known::MemoryIndex) || id == builtins.global(Known::MemorySlice) {
            let sliced = id == builtins.global(Known::MemorySlice);
            if args.len() != if sliced { 6 } else { 5 } {
                return Err(self.kernel.refuse(at, Why::Arity));
            }
            let Some(from) = word(&args[3]) else {
                return stuck(self);
            };
            let Some((cell, mut path)) = self.place_of(&args[2]) else {
                return self.address_inside(sliced, args, from, at);
            };
            let Some(len) = self.length(&args[1], cell, &path)? else {
                return stuck(self);
            };
            let step = if sliced {
                let Some(count) = word(&args[4]) else {
                    return stuck(self);
                };
                if from.checked_add(count).is_none_or(|end| end > len) {
                    return stuck(self);
                }
                Step::Range { from, count, len }
            } else {
                if from >= len {
                    return stuck(self);
                }
                Step::Index { index: from, len }
            };
            path.push(step);
            self.tick()?;
            let place = self.token(at)?;
            let Some(symbol) = address(&place) else {
                return Err(self.malformed(at));
            };
            self.places.insert(symbol, (cell, path));
            // The address, and the equation that names it, which is erased.
            let same = self.token(at)?;
            return Ok(Some(Next::Go(Control::Return(Value::new(
                ValueKind::Tuple(few![place, same]),
            )))));
        }
        if id == builtins.global(Known::MemoryAlloca) {
            if args.len() != 2 {
                return Err(self.kernel.refuse(at, Why::Arity));
            }
            let Some(count) = word(&args[1]) else {
                return stuck(self);
            };
            self.tick()?;
            if count > crate::memory::MAX_SLOTS {
                return Err(self.kernel.refuse(at, Why::Limit));
            }
            let cells = usize::try_from(count).map_err(|_| self.kernel.refuse(at, Why::Limit))?;
            let place = self.token(at)?;
            let Some(symbol) = address(&place) else {
                return Err(self.malformed(at));
            };
            let made = Content::Array(vec![Content::Empty; cells]);
            if let Err(fault) = self.memory.open_unmarked(symbol, made) {
                return self.fault(fault, at).map(Some);
            }
            let access = self.token(at)?;
            return Ok(Some(Next::Go(Control::Return(Value::new(
                ValueKind::Tuple(few![place, access]),
            )))));
        }
        if id == builtins.global(Known::MemoryMoveArray) {
            if args.len() != 9 {
                return Err(self.kernel.refuse(at, Why::Arity));
            }
            let (Some((source, from)), Some((target, to))) =
                (self.place_of(&args[5]), self.place_of(&args[6]))
            else {
                return stuck(self);
            };
            let len = self.length(&args[1], source, &from)?;
            let Some(len) = len.and_then(|len| usize::try_from(len).ok()) else {
                return stuck(self);
            };
            self.tick()?;
            self.spend(len as u64)?;
            let moved = match self.get_place(source, &from) {
                Ok(moved) => moved,
                Err(fault) => return self.fault(fault, at).map(Some),
            };
            let emptied = Content::Array(vec![Content::Empty; len]);
            for (cell, path, content) in [(target, to, moved), (source, from, emptied)] {
                match self.put_place(cell, &path, content) {
                    Ok(old) => {
                        let mut held = Vec::new();
                        old.values_into(&mut held);
                        discard(held);
                    }
                    Err(fault) => return self.fault(fault, at).map(Some),
                }
            }
            let (left, right) = (self.token(at)?, self.token(at)?);
            return Ok(Some(Next::Go(Control::Return(Value::new(
                ValueKind::Tuple(few![left, right]),
            )))));
        }
        Ok(None)
    }

    /// A call of `index` or `slice` of `memory.lus` on an address that is
    /// no cell of this memory but an address of static memory, as `.pointer` of
    /// a constant or the name of a cell of static memory: the address it
    /// gives is the one its type names,
    /// `at_cell(at, i)` or `at_offset(at, from, count)`, at a closed index
    /// inside the array. Such an address is a symbol and a constant offset,
    /// and no call runs (`lang.md` 2.15). `arguments` are those of the call, and
    /// `from` its index.
    fn address_inside(
        &mut self,
        sliced: bool,
        args: &[Value],
        from: u64,
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let (made, id) = match sliced {
            true => (
                builtins.global(Known::MemoryAtOffset),
                builtins.global(Known::MemorySlice),
            ),
            false => (
                builtins.global(Known::MemoryAtCell),
                builtins.global(Known::MemoryIndex),
            ),
        };
        let (Some(made), Some(id)) = (made, id) else {
            return Ok(Some(Next::Stuck(Stuck::Other)));
        };
        let stuck = |machine: &Self| Ok(Some(Next::Stuck(machine.waiting(id, args.to_vec()))));
        if !apart(self.kernel, |kernel| {
            crate::statics::is_address_value(kernel, &args[2])
        })? {
            return stuck(self);
        }
        let len = apart(self.kernel, |kernel| eval::closed_number(kernel, &args[1]))?;
        let Some(len) = len.and_then(|len| u64::try_from(len).ok()) else {
            return stuck(self);
        };
        let nat = |number: u64| Value::new(ValueKind::Nat(BigUint::from(number)));
        let mut given = vec![args[0].clone(), args[1].clone(), args[2].clone(), nat(from)];
        if sliced {
            let ValueKind::Integer(_, count) = args[4].kind() else {
                return stuck(self);
            };
            let count = *count;
            if from.checked_add(count).is_none_or(|end| end > len) {
                return stuck(self);
            }
            given.push(nat(count));
        } else if from >= len {
            return stuck(self);
        }
        self.tick()?;
        let place = Value::new(ValueKind::Global(made, few![Elim::App(given.into())], None));
        // The address is the one the equation names, so the equation is
        // `.Reflexivity`. A range is no value form (`lang.md` 2.15), and its
        // equation, erased, is a token of the run.
        let same = match self.cell_equation(&args[0], &place)? {
            Some(same) if !sliced => same,
            _ => self.token(at)?,
        };
        Ok(Some(Next::Go(Control::Return(Value::new(
            ValueKind::Tuple(few![place, same]),
        )))))
    }

    /// `.Reflexivity` of `Equal(Pointer(ty), place, place)`, the equation `index` gives
    /// for the address `place` of a cell of type `ty`.
    fn cell_equation(&mut self, ty: &Value, place: &Value) -> Result<Option<Value>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let (Some(reference), Some(eq)) = (
            builtins.global(Known::MemoryPointer),
            builtins.type_con(Known::PreludeEqual),
        ) else {
            return Ok(None);
        };
        let reference = Value::new(ValueKind::Global(
            reference,
            few![Elim::App(few![ty.clone()])],
            None,
        ));
        let proposition = Value::new(ValueKind::type_con(
            eq,
            few![reference, place.clone(), place.clone()],
        ));
        apart(self.kernel, |kernel| eval::refl_of(kernel, &proposition))
    }

    /// The type of the record a cell of type `ty` holds: the type of the
    /// value of a some-type, `ty` itself otherwise (`lang.md` 2.10).
    fn record_type(&mut self, ty: &Value) -> Result<Value, Refusal> {
        let at = self.at;
        match self.some_type(ty)? {
            Some((telescope, last)) => {
                let mut before = Vec::with_capacity(last);
                for _ in 0..last {
                    before.push(self.token(at)?);
                }
                self.value_type(&telescope, last, &before)
            }
            None => Ok(ty.clone()),
        }
    }

    /// The fields of the record of type `ty` at `path` inside the cell at
    /// `cell`, each with what it holds and how it is held: erased, in the
    /// program, or a token (`lang.md` 2.10). `None` when the place holds no
    /// record of a type of one constructor.
    fn record_at(
        &mut self,
        cell: Lvl,
        path: &[Step],
        ty: &Value,
    ) -> Result<Option<Vec<Held>>, Refusal> {
        let at = self.at;
        let ty = self.record_type(ty)?;
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, &ty))?;
        let ValueKind::TypeCon(id, args, ..) = ty.kind() else {
            return Ok(None);
        };
        let content = match self.get_place(cell, path) {
            Ok(content) => content,
            Err(_) => return Ok(None),
        };
        let signature = self.kernel.signature;
        let store = self.kernel.store;
        let Some(decl) = signature.type_con(*id) else {
            return Err(self.malformed(at));
        };
        let count = store.telescope_len(decl.own_params) as usize;
        let kernel: &Kernel<'_, S> = self.kernel;
        let (ctor, params, held): (_, Vec<Value>, Vec<Option<Value>>) = match &content {
            Content::Value(value) | Content::Bytes(_, Some(value)) => {
                match record_fields(kernel, value) {
                    Some((Head::Ctor(ctor, params), fields)) => {
                        (ctor, params, fields.into_iter().map(Some).collect())
                    }
                    _ => return Ok(None),
                }
            }
            Content::Bytes(_, None) => return Ok(None),
            Content::Record(head, fields) => {
                let (ctor, params) = match head {
                    Head::Ctor(ctor, params) => (*ctor, params.clone()),
                    Head::Unknown => match (decl.ctors.as_slice(), args.get(..count)) {
                        (&[only], Some(params)) => (only, params.to_vec()),
                        _ => return Ok(None),
                    },
                    Head::Tuple => return Ok(None),
                };
                let held = fields
                    .iter()
                    .map(|field| match field {
                        Content::Value(value) => Some(value.clone()),
                        _ => None,
                    })
                    .collect();
                (ctor, params, held)
            }
            Content::Empty => match (decl.ctors.as_slice(), args.get(..count)) {
                (&[only], Some(params)) => (only, params.to_vec(), Vec::new()),
                _ => return Ok(None),
            },
            Content::Array(_) => return Ok(None),
        };
        let Some(fields) = signature.ctor(ctor).map(|data| data.own_fields) else {
            return Err(self.malformed(at));
        };
        let telescope = Telescope::of_term(Env::new().extend(&params), fields);
        let list = eval::binders(self.kernel, &telescope, at)?;
        let mut values = Vec::with_capacity(list.len());
        let mut out = Vec::with_capacity(list.len());
        for (number, binder) in list.iter().enumerate() {
            let field_ty = apart(self.kernel, |kernel| {
                eval::binder_type(kernel, &telescope, binder, &values)
            })?;
            let cx = self.cx;
            let class = apart(self.kernel, |kernel| {
                class::counting(kernel, cx, binder.written, &field_ty)
            })?;
            let value = held.get(number).cloned().flatten();
            values.push(match &value {
                Some(value) => value.clone(),
                None => self.token(at)?,
            });
            out.push((class, value));
        }
        Ok(Some(out))
    }

    /// The cut of a record (`lang.md` 2.10), bound to the tuple type `ty`
    /// of its pieces: for each field that is not erased, the access to it
    /// where it is in the program, or the token it holds, then the shell.
    /// The record is read where the shell says it is. `None` when no record
    /// of this memory is there.
    ///
    /// # Cost
    ///
    /// One step, a [`crate::eval::whnf`] of `ty`, and one [`Machine::record_at`],
    /// which clones the whole cell and, for each field of the record, evaluates its
    /// type under the fields before it and its class: quadratic in the number of
    /// fields.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`].
    pub(super) fn cut_record(&mut self, ty: &Value, at: Origin) -> Result<Option<Value>, Refusal> {
        self.tick()?;
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(None);
        };
        let list = eval::binders(self.kernel, telescope, at)?;
        let Some((last, before)) = list.split_last() else {
            return Ok(None);
        };
        // The shell comes last and names the tokens before it; the record
        // and its address, which are read here, name none of them.
        let earlier = eval::fresh(self.cx.depth(), before.len());
        let shell_ty = apart(self.kernel, |kernel| {
            let shell = eval::binder_type(kernel, telescope, last, &earlier)?;
            eval::whnf(kernel, &shell)
        })?;
        let shell_id = self.kernel.signature.builtins().global(Known::MemoryShell);
        let (record, place) = match shell_ty.kind() {
            ValueKind::Global(id, spine, ..) if Some(*id) == shell_id => match spine.as_slice() {
                [Elim::App(args)] if args.len() >= 2 => (args[0].clone(), args[1].clone()),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Some((cell, path)) = self.place_of(&place) else {
            return Ok(None);
        };
        let Some(fields) = self.record_at(cell, &path, &record)? else {
            return Ok(None);
        };
        let shell = self.token(at)?;
        let Some(symbol) = address(&shell) else {
            return Err(self.malformed(at));
        };
        self.shells.insert(symbol, (cell, path, record));
        let mut pieces = Vec::new();
        for (class, value) in fields {
            match class {
                lus_term::ids::Class::Zero => {}
                lus_term::ids::Class::Tracked => match value {
                    Some(value) => pieces.push(value),
                    None => return Ok(None),
                },
                _ => pieces.push(self.token(at)?),
            }
        }
        pieces.push(shell);
        Ok(Some(Value::new(ValueKind::Tuple(pieces.into()))))
    }

    /// The mend of a record (`lang.md` 2.10): the shell its cut gave, and a
    /// piece for each field that is not erased. Each token is put back in
    /// its field, and what is in the program was written in place. It
    /// gives the access to the record.
    ///
    /// # Cost
    ///
    /// One step, one lazy evaluation for each part, one [`Machine::record_at`] (as in
    /// [`Machine::cut_record`]) and one [`crate::memory::Memory::put_place`] for each tracked field,
    /// each walking the slots of what it replaces and puts.
    ///
    /// # Called by
    ///
    /// [`Machine::eval`].
    pub(super) fn mend_record(
        &mut self,
        parts: Range<TermId>,
        env: &Env,
        at: Origin,
    ) -> Result<Next, Refusal> {
        self.tick()?;
        let store = self.kernel.store;
        let terms = store.terms(parts).to_vec();
        let mut given = Vec::with_capacity(terms.len());
        for term in terms {
            given.push(self.lazy(env, term)?);
        }
        let Some((shell, pieces)) = given.split_first() else {
            return Err(self.malformed(at));
        };
        let Some((cell, path, record)) =
            address(shell).and_then(|shell| self.shells.remove(&shell))
        else {
            return Ok(Next::Stuck(Stuck::Other));
        };
        let Some(fields) = self.record_at(cell, &path, &record)? else {
            return Ok(Next::Stuck(Stuck::Other));
        };
        let mut pieces = pieces.iter();
        for (number, (class, _)) in fields.into_iter().enumerate() {
            if class == lus_term::ids::Class::Zero {
                continue;
            }
            let Some(piece) = pieces.next() else {
                return Err(self.malformed(at));
            };
            if class == lus_term::ids::Class::Tracked {
                let mut inside = path.clone();
                inside.push(Step::Field(number));
                if let Err(fault) = self.put_place(cell, &inside, Content::Value(piece.clone())) {
                    return self.fault(fault, at);
                }
            }
        }
        let access = self.token(at)?;
        Ok(Next::Go(Control::Return(access)))
    }

    /// True when the global `id`, of type `ty`, is a tracked function: it
    /// emits no code (`lang.md` 2.5).
    ///
    /// # Cost
    ///
    /// One lookup after the first time a global is asked, kept for the run; the first
    /// costs one [`crate::class::kind_of_function`] of `ty`.
    ///
    /// # Called by
    ///
    /// [`Machine::call_global`].
    pub(super) fn is_tracked(&mut self, id: GlobalId, ty: &Value) -> Result<bool, Refusal> {
        if let Some(&tracked) = self.tracked.get(&id) {
            return Ok(tracked);
        }
        let cx = self.cx;
        let kind = apart(self.kernel, |kernel| {
            class::kind_of_function(kernel, cx, ty)
        })?;
        let tracked = kind == Some(Kind::Tracked);
        self.tracked.insert(id, tracked);
        Ok(tracked)
    }

    /// What a call of a tracked function of type `ty` on `arguments` gives: a
    /// token, or a tuple of them when its result is a tuple.
    ///
    /// # Cost
    ///
    /// One [`crate::eval::open`] of the result and one [`crate::eval::whnf`], a
    /// clone of the binders of a tuple result, and one token for each field.
    ///
    /// # Called by
    ///
    /// [`Machine::apply`], [`Machine::call_global`].
    pub(super) fn tokens(
        &mut self,
        ty: &Value,
        args: &[Value],
        at: Origin,
    ) -> Result<Value, Refusal> {
        let ValueKind::Pi(_, closure, _) = ty.kind() else {
            return self.token(at);
        };
        let result = apart(self.kernel, |kernel| {
            let result = eval::open(kernel, closure, args, at)?;
            eval::whnf(kernel, &result)
        })?;
        let ValueKind::TupleTy(telescope, _) = result.kind() else {
            return self.token(at);
        };
        let count = eval::binders(self.kernel, telescope, at)?.len();
        let mut fields = Vec::with_capacity(count);
        for _ in 0..count {
            fields.push(self.token(at)?);
        }
        let tokens = Value::new(ValueKind::Tuple(fields.into()));
        self.given_tokens.insert(tokens.address(), tokens.clone());
        Ok(tokens)
    }
}

// ---- the bytes of a place ----------------------------------------------------

/// A path with its views taken, and the last view with its two types where
/// a read or a write is at the type it sees.
type Viewed = (Vec<Step>, Option<(Value, Value)>);

impl<S: Terms> Machine<'_, '_, '_, S> {
    /// `retype(T, U, at, fits)` of a place of this memory: the address of
    /// the same place seen at `U`, a symbol whose path ends with a view of
    /// it (`lang.md` 2.15). The proof is not read.
    fn retype_call(&mut self, args: &[Value], at: Origin) -> Result<Option<Next>, Refusal> {
        let [from, to, address_of, _] = args else {
            return Err(self.kernel.refuse(at, Why::Arity));
        };
        let Some((cell, mut path)) = self.place_of(address_of) else {
            return Ok(None);
        };
        let number =
            u32::try_from(self.views.len()).map_err(|_| self.kernel.refuse(at, Why::Limit))?;
        self.views.push((from.clone(), to.clone()));
        path.push(Step::View(number));
        self.tick()?;
        let place = self.token(at)?;
        let Some(symbol) = address(&place) else {
            return Err(self.malformed(at));
        };
        self.places.insert(symbol, (cell, path));
        Ok(Some(Next::Go(Control::Return(place))))
    }

    /// The calls of `bytes.lus` and of `memory.lus` on bytes that have an
    /// equation in this memory: `retype` of a place, `number` of a literal,
    /// which is a value form, and `freeze_bytes`, the numbers of bytes that
    /// are numbers (`lang.md` 2.15). `None` for any other call.
    ///
    /// # Cost
    ///
    /// One step for `retype` and `number`, and one more entry in the table
    /// of views and of places for `retype`. `freeze_bytes` clones the place
    /// it reads and forces each byte and its number: linear in the bytes.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::view_of`, the views and the bytes of
    /// the checker's memory, `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// [`Machine::call_global`].
    pub(super) fn byte_call(
        &mut self,
        id: GlobalId,
        args: &[Value],
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let id = Some(id);
        if id == builtins.global(Known::MemoryRetype) {
            return self.retype_call(args, at);
        }
        if id == builtins.global(Known::BytesNumber) {
            let [digit] = args else {
                return Ok(None);
            };
            if !matches!(digit.kind(), ValueKind::Integer(..)) {
                return Ok(None);
            }
            self.tick()?;
            let Some(number) = id else {
                return Ok(None);
            };
            let call = Value::new(ValueKind::Global(
                number,
                few![Elim::App(args.iter().cloned().collect())],
                None,
            ));
            return Ok(Some(Next::Go(Control::Return(call))));
        }
        if id == builtins.global(Known::BytesFreezeBytes) {
            return self.freeze_bytes(args, at);
        }
        Ok(None)
    }

    /// `freeze_bytes(count, at)`: the numbers of the bytes at `at`, which
    /// stay. A byte nothing defined and a piece of an address have no
    /// number here, and the call is stuck at its extern.
    fn freeze_bytes(&mut self, args: &[Value], at: Origin) -> Result<Option<Next>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let (Some(freeze), Some(number)) = (
            builtins.global(Known::BytesFreezeBytes),
            builtins.global(Known::BytesNumber),
        ) else {
            return Ok(None);
        };
        let stuck = |machine: &Self| Ok(Some(Next::Stuck(machine.waiting(freeze, args.to_vec()))));
        if args.len() != 6 {
            return Err(self.kernel.refuse(at, Why::Arity));
        }
        let Some((cell, path)) = self.place_of(&args[4]) else {
            return Ok(None);
        };
        let Some((path, view)) = self.through_views(cell, &path, at)? else {
            return stuck(self);
        };
        self.tick()?;
        let content = match self.get_place(cell, &path) {
            Ok(content) => content,
            Err(fault) => return self.fault(fault, at).map(Some),
        };
        let cells = match (&content, view) {
            (Content::Bytes(cells, _), _) => cells.clone(),
            (Content::Array(cells), None) => cells.clone(),
            _ => return stuck(self),
        };
        let mut digits = Vec::with_capacity(cells.len());
        for cell in &cells {
            let Content::Value(byte) = cell else {
                return stuck(self);
            };
            let byte = apart(self.kernel, |kernel| eval::whnf(kernel, byte))?;
            match byte.kind() {
                ValueKind::Global(head, spine, ..) if *head == number => match spine.as_slice() {
                    [Elim::App(found)] if found.len() == 1 => {
                        let digit = apart(self.kernel, |kernel| eval::whnf(kernel, &found[0]))?;
                        if !matches!(digit.kind(), ValueKind::Integer(..)) {
                            return stuck(self);
                        }
                        digits.push(digit);
                    }
                    _ => return stuck(self),
                },
                _ => return stuck(self),
            }
        }
        self.spend(digits.len() as u64)?;
        let byte_type = lus_term::integer::IntegerType {
            sign: lus_term::integer::Sign::Unsigned,
            width: lus_term::integer::Width::W8,
        };
        let elem = crate::integers::type_value(self.kernel, byte_type);
        let Some(elem) = elem else {
            return Err(self.malformed(at));
        };
        let values = self.list(&elem, digits, at)?;
        let mut fields = vec![values];
        for _ in 0..4 {
            fields.push(self.token(at)?);
        }
        Ok(Some(Next::Go(Control::Return(Value::new(
            ValueKind::Tuple(fields.into()),
        )))))
    }

    /// The path of a read or a write with each view of a place taken: a
    /// view at the type of the place is no step, and any other turns the
    /// place into its bytes, where the steps after it are elements of a
    /// byte array. The last view, with its two types, where the read or
    /// the write is at the type it sees. `None` where the run is stuck.
    fn through_views(
        &mut self,
        cell: Lvl,
        path: &[Step],
        at: Origin,
    ) -> Result<Option<Viewed>, Refusal> {
        let mut out: Vec<Step> = Vec::with_capacity(path.len());
        for (place, step) in path.iter().enumerate() {
            let Step::View(number) = *step else {
                out.push(*step);
                continue;
            };
            let Some((from, to)) = self.views.get(number as usize).cloned() else {
                return Err(self.malformed(at));
            };
            if self.same_type(&from, &to, 0)? {
                continue;
            }
            if !self.as_bytes(cell, &out, &from, at)? {
                return Ok(None);
            }
            if place.saturating_add(1) == path.len() {
                return Ok(Some((out, Some((from, to)))));
            }
            // Inside a view, only the elements of a byte array are places.
            if self.byte_element(&to)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some((out, None)))
    }

    /// Turns the place at `path` of the cell, of the type `ty`, into its
    /// bytes where it is not already: the bytes of its value, kept beside
    /// them, or `size(ty)` bytes that hold nothing. False where the run is
    /// stuck.
    fn as_bytes(
        &mut self,
        cell: Lvl,
        path: &[Step],
        ty: &Value,
        at: Origin,
    ) -> Result<bool, Refusal> {
        let content = match self.get_place(cell, path) {
            Ok(content) => content,
            Err(_) => return Ok(false),
        };
        let bytes = match content {
            Content::Bytes(..) => return Ok(true),
            Content::Empty => {
                let Some(size) = self.size_of(ty)? else {
                    return Ok(false);
                };
                Content::Bytes(vec![Content::Empty; size], None)
            }
            other => {
                let Some(value) = self.load(ty, &other)? else {
                    return Ok(false);
                };
                let Some(items) = self.bytes_of_value(ty, &value, at)? else {
                    return Ok(false);
                };
                Content::Bytes(items, Some(value))
            }
        };
        match self.put_place(cell, path, bytes) {
            Ok(old) => {
                let mut held = Vec::new();
                old.values_into(&mut held);
                discard(held);
                Ok(true)
            }
            Err(_) => Ok(false),
        }
    }

    /// A read or a write at the type `to` of the bytes of a place of the
    /// type `from`: the value the bytes are read as, or the bytes of the
    /// value written in place of the first ones.
    fn view_call(
        &mut self,
        id: GlobalId,
        (cell, path): (Lvl, &[Step]),
        (from, to): (&Value, &Value),
        (args, shape): (&[Value], Shape),
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        let stuck = |machine: &Self| Ok(Some(Next::Stuck(machine.waiting(id, args.to_vec()))));
        let Ok(Content::Bytes(mut items, was)) = self.get_place(cell, path) else {
            return stuck(self);
        };
        let done = match shape.value {
            Some(value) => {
                let Some(value) = args.get(value) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                let written = match self.byte_element(to)? {
                    Some(_) => match list_items(self.kernel, value) {
                        Some(items) => items.into_iter().map(Content::Value).collect(),
                        None => return stuck(self),
                    },
                    None => match self.bytes_of_value(to, value, at)? {
                        Some(written) => written,
                        None => return stuck(self),
                    },
                };
                if written.len() > items.len() {
                    return Err(self.malformed(at));
                }
                self.spend(written.len() as u64)?;
                for (place, byte) in written.into_iter().enumerate() {
                    if let Some(slot) = items.get_mut(place) {
                        *slot = byte;
                    }
                }
                match self.put_place(cell, path, Content::Bytes(items, None)) {
                    Ok(old) => {
                        let mut held = Vec::new();
                        old.values_into(&mut held);
                        discard(held);
                    }
                    Err(fault) => return self.fault(fault, at).map(Some),
                }
                vec![self.token(at)?]
            }
            None => {
                let Some(got) = self.read_bytes((from, to), &items, was.as_ref())? else {
                    return stuck(self);
                };
                self.spend(1)?;
                let access = if shape.moves {
                    let emptied = Content::Bytes(vec![Content::Empty; items.len()], None);
                    if let Err(fault) = self.put_place(cell, path, emptied) {
                        return self.fault(fault, at).map(Some);
                    }
                    self.token(at)?
                } else {
                    match args.last() {
                        Some(access) => access.clone(),
                        None => return Err(self.kernel.refuse(at, Why::Arity)),
                    }
                };
                vec![got, self.token(at)?, access]
            }
        };
        Ok(Some(Next::Go(Control::Return(Value::new(
            ValueKind::Tuple(done.into()),
        )))))
    }

    /// The value the bytes `items` of a place of the type `place` are, read
    /// at the type `at`: the value they were made from where `at` is the
    /// type of the place, the list of the bytes at a byte array, a byte,
    /// and an integer from its numbers, the lowest first. `None` for
    /// anything else, where the run is stuck.
    fn read_bytes(
        &mut self,
        (place, at): (&Value, &Value),
        items: &[Content],
        was: Option<&Value>,
    ) -> Result<Option<Value>, Refusal> {
        if let Some(value) = was
            && self.same_type(place, at, 0)?
        {
            return Ok(Some(value.clone()));
        }
        let byte = |content: &Content| match content {
            Content::Value(value) => Some(value.clone()),
            _ => None,
        };
        let origin = self.at;
        if let Some(elem) = self.byte_element(at)? {
            let at_ty = apart(self.kernel, |kernel| eval::whnf(kernel, at))?;
            let ValueKind::Array(_, len) = at_ty.kind() else {
                return Ok(None);
            };
            let Some(count) = apart(self.kernel, |kernel| eval::closed_number(kernel, len))?
                .and_then(|count| usize::try_from(count).ok())
            else {
                return Ok(None);
            };
            let mut values = Vec::with_capacity(count);
            for item in items.iter().take(count) {
                match byte(item) {
                    Some(value) => values.push(value),
                    None => return Ok(None),
                }
            }
            if values.len() != count {
                return Ok(None);
            }
            return self.list(&elem, values, origin).map(Some);
        }
        if self.is_byte(at)? {
            return Ok(items.first().and_then(byte));
        }
        let integer = apart(self.kernel, |kernel| {
            crate::integers::closed_type(kernel, at)
        })?;
        let Some(integer) = integer else {
            return Ok(None);
        };
        let Some(number) = self.kernel.signature.builtins().global(Known::BytesNumber) else {
            return Ok(None);
        };
        let count = integer.width.bytes() as usize;
        let mut bits = 0u64;
        for (place, item) in items.iter().take(count).enumerate() {
            let Some(value) = byte(item) else {
                return Ok(None);
            };
            let value = apart(self.kernel, |kernel| eval::whnf(kernel, &value))?;
            let digit = match value.kind() {
                ValueKind::Global(head, spine, ..) if *head == number => match spine.as_slice() {
                    [Elim::App(found)] if found.len() == 1 => {
                        let digit = apart(self.kernel, |kernel| eval::whnf(kernel, &found[0]))?;
                        match digit.kind() {
                            ValueKind::Integer(_, digit) => *digit,
                            _ => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            };
            bits |= (digit & 0xff) << (8 * place);
        }
        Ok(Some(crate::integers::literal_value(integer, bits)))
    }

    /// The bytes of `value: ty`, those `to_bytes` of `bytes.lus` gives,
    /// computed as the checker computes a type: each a `Byte`, or nothing.
    /// `None` where they are stuck.
    fn bytes_of_value(
        &mut self,
        ty: &Value,
        value: &Value,
        at: Origin,
    ) -> Result<Option<Vec<Content>>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let (Some(to_bytes), Some(cons), Some(nil), Some(full), Some(empty)) = (
            builtins.global(Known::BytesToBytes),
            builtins.ctor(Known::PreludeListPrepend),
            builtins.ctor(Known::PreludeListNil),
            builtins.ctor(Known::PreludeContentInitialized),
            builtins.ctor(Known::PreludeContentUninitialized),
        ) else {
            return Ok(None);
        };
        let Some(body) = self
            .kernel
            .signature
            .global(to_bytes)
            .and_then(|decl| decl.body())
        else {
            return Ok(None);
        };
        let function = apart(self.kernel, |kernel| eval::eval(kernel, &Env::new(), body))?;
        let mut rest = apart(self.kernel, |kernel| {
            eval::apply(kernel, &function, few![ty.clone(), value.clone()], at)
        })?;
        let mut bytes = Vec::new();
        loop {
            self.tick()?;
            let forced = apart(self.kernel, |kernel| eval::whnf(kernel, &rest))?;
            match forced.kind() {
                ValueKind::Ctor(ctor, args, ..) if *ctor == cons => {
                    let [_, item, tail] = args.as_slice() else {
                        return Ok(None);
                    };
                    let item = apart(self.kernel, |kernel| eval::whnf(kernel, item))?;
                    bytes.push(match item.kind() {
                        ValueKind::Ctor(ctor, args, ..) if *ctor == full => match args.last() {
                            Some(byte) => Content::Value(byte.clone()),
                            None => return Ok(None),
                        },
                        ValueKind::Ctor(ctor, ..) if *ctor == empty => Content::Empty,
                        _ => return Ok(None),
                    });
                    rest = tail.clone();
                }
                ValueKind::Ctor(ctor, ..) if *ctor == nil => return Ok(Some(bytes)),
                _ => return Ok(None),
            }
        }
    }

    /// The number `size(ty)` of `memory.lus` gives.
    fn size_of(&mut self, ty: &Value) -> Result<Option<usize>, Refusal> {
        let Some(size) = self.kernel.signature.builtins().global(Known::MemorySize) else {
            return Ok(None);
        };
        let call = Value::new(ValueKind::Global(
            size,
            few![Elim::App(few![ty.clone()])],
            None,
        ));
        let number = apart(self.kernel, |kernel| eval::closed_number(kernel, &call))?;
        Ok(number.and_then(|number| usize::try_from(number).ok()))
    }

    /// The element type of `ty` where it is an array of `Byte`.
    fn byte_element(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let Some(elem) = self.element(ty)? else {
            return Ok(None);
        };
        Ok(self.is_byte(&elem)?.then_some(elem))
    }

    /// Whether `ty` is `Byte`.
    fn is_byte(&mut self, ty: &Value) -> Result<bool, Refusal> {
        let byte = self.kernel.signature.builtins().global(Known::PreludeByte);
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        Ok(match ty.kind() {
            ValueKind::Global(id, spine, ..) => spine.is_empty() && Some(*id) == byte,
            _ => false,
        })
    }

    /// Whether two closed types are one, read by their formers and their
    /// arguments. It says no where it cannot tell: the place is then read
    /// through its bytes.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::same_type`.
    fn same_type(&mut self, one: &Value, other: &Value, rec: u32) -> Result<bool, Refusal> {
        if rec >= 64 {
            return Ok(false);
        }
        let next = rec.saturating_add(1);
        let one = apart(self.kernel, |kernel| eval::whnf(kernel, one))?;
        let other = apart(self.kernel, |kernel| eval::whnf(kernel, other))?;
        let all = |machine: &mut Self, left: &[Value], right: &[Value]| -> Result<bool, Refusal> {
            if left.len() != right.len() {
                return Ok(false);
            }
            for (a, b) in left.iter().zip(right) {
                if !machine.same_type(a, b, next)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        Ok(match (one.kind(), other.kind()) {
            (ValueKind::TypeCon(a, left, ..), ValueKind::TypeCon(b, right, ..)) => {
                a == b && all(self, left, right)?
            }
            (ValueKind::Ctor(a, left, ..), ValueKind::Ctor(b, right, ..)) => {
                a == b && all(self, left, right)?
            }
            (ValueKind::Array(a, n), ValueKind::Array(b, m)) => {
                self.same_type(a, b, next)? && self.same_type(n, m, next)?
            }
            (ValueKind::Global(a, left, ..), ValueKind::Global(b, right, ..)) => {
                let args = |spine: &crate::value::Spine| -> Option<Vec<Value>> {
                    let mut out = Vec::new();
                    for elim in spine.iter() {
                        match elim {
                            Elim::App(args) => out.extend(args.iter().cloned()),
                            _ => return None,
                        }
                    }
                    Some(out)
                };
                match (args(left), args(right)) {
                    (Some(left), Some(right)) => a == b && all(self, &left, &right)?,
                    _ => false,
                }
            }
            (ValueKind::Integer(a, x), ValueKind::Integer(b, y)) => a == b && x == y,
            _ => {
                let left = apart(self.kernel, |kernel| eval::closed_number(kernel, &one))?;
                let right = apart(self.kernel, |kernel| eval::closed_number(kernel, &other))?;
                matches!((left, right), (Some(a), Some(b)) if a == b)
            }
        })
    }
}
