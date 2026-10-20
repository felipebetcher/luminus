//! What the strict evaluator does with memory (`lang.md` 2.10, 2.15): the
//! cell of a local with an address, the arrays `[a, b]` and `[e; n]`, the
//! reads and the writes of `memory.lus`, whole and at an index, at a cell or
//! at a cell inside one (`places`), the address of an element `index` gives,
//! and the tokens a tracked function gives.
//!
//! An array that runs is the list of its elements. In a cell it is one cell
//! for each element, so a write at an index changes one of them.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::term::{Form, Range, Term};
use num_bigint::BigUint;

use super::places::Source;
use super::{Control, Frame, Kind, Machine, Next, Stuck, address, discard};
use crate::eval::{self, apart};
use crate::memory::{Content, Fault, Whole};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Refusal, Why, class};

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

impl Machine<'_, '_, '_> {
    /// True when `term` is a call that is no term, or a form of memory that
    /// makes or takes a token: it runs where it is written (rule 6 of
    /// `lang.md` 1.3, 2.15).
    pub(super) fn acts(&self, term: TermId) -> bool {
        let store = self.kernel.store;
        match store.term(term) {
            Some(Term::Form(id)) => store.form(id).is_some_and(Form::acts),
            Some(Term::App(fun, _)) => match store.term(fun) {
                Some(Term::Global(id)) => self.kernel.signature.is_action(id),
                _ => false,
            },
            _ => false,
        }
    }

    /// The empty list of elements of type `elem`.
    pub(super) fn nil(&self, elem: &Value, at: Origin) -> Result<Value, Refusal> {
        match self.kernel.signature.builtins().nil {
            Some(nil) => Ok(Value::new(ValueKind::Ctor(nil, vec![elem.clone()]))),
            None => Err(self.malformed(at)),
        }
    }

    /// `item` in front of `list`, a list of elements of type `elem`.
    pub(super) fn cons(
        &self,
        elem: &Value,
        item: Value,
        list: Value,
        at: Origin,
    ) -> Result<Value, Refusal> {
        match self.kernel.signature.builtins().cons {
            Some(cons) => Ok(Value::new(ValueKind::Ctor(
                cons,
                vec![elem.clone(), item, list],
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

    /// The cell of a local of the type `ty` (`lang.md` 2.10): its address,
    /// the access to it, and its frame mark, three symbols. The cell is
    /// empty, and keeps its type: a path inside it is read along it.
    pub(super) fn cell(&mut self, ty: TermId, env: &Env, at: Origin) -> Result<Next, Refusal> {
        self.tick()?;
        let ty = self.lazy(env, ty)?;
        let place = self.token(at)?;
        let access = self.token(at)?;
        let frame = self.token(at)?;
        let (Some(cell), Some(mark)) = (address(&place), address(&frame)) else {
            return Err(self.malformed(at));
        };
        if let Err(fault) = self.memory.open(cell, mark, ty) {
            return self.fault(fault, at);
        }
        let parts = vec![place, access, frame];
        Ok(Next::Go(Control::Return(Value::new(ValueKind::Tuple(
            parts,
        )))))
    }

    /// The end of the cell of a local: the cell of that frame mark is gone.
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
        let Some(elem) = self.element(ty)? else {
            return Ok(Some(Content::Value(value.clone())));
        };
        let nested = self.element(&elem)?.is_some();
        let builtins = self.kernel.signature.builtins();
        let (nil, cons) = (builtins.nil, builtins.cons);
        let mut cells = Vec::new();
        let mut rest = value.clone();
        loop {
            let next = match rest.kind() {
                ValueKind::Ctor(ctor, args) if Some(*ctor) == cons => {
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
                ValueKind::Ctor(ctor, _) if Some(*ctor) == nil => break,
                _ => return Ok(None),
            };
            rest = next;
        }
        Ok(Some(Content::Array(elem, cells)))
    }

    /// The value a read gives of `content`: an array is the list of its
    /// cells, and a record its fields made back into it. `None` when a cell
    /// of it holds nothing.
    fn load(&mut self, content: &Content) -> Result<Option<Value>, Refusal> {
        let (elem, cells) = match content {
            Content::Empty => return Ok(None),
            Content::Value(value) => return Ok(Some(value.clone())),
            Content::Array(elem, cells) => (Some(elem), cells),
            Content::Record(_, cells) => (None, cells),
        };
        let at = self.at;
        let mut items = Vec::with_capacity(cells.len());
        for cell in cells {
            eval::enter(self.kernel, at)?;
            let item = self.load(cell);
            eval::leave(self.kernel);
            match item? {
                Some(item) => items.push(item),
                None => return Ok(None),
            }
        }
        match (content, elem) {
            (_, Some(elem)) => self.list(elem, items, at).map(Some),
            (Content::Record(Whole::Ctor(ctor, params), _), None) => {
                self.spend(items.len() as u64)?;
                let mut args = params.clone();
                args.extend(items);
                Ok(Some(Value::new(ValueKind::Ctor(*ctor, args))))
            }
            _ => {
                self.spend(items.len() as u64)?;
                Ok(Some(Value::new(ValueKind::Tuple(items))))
            }
        }
    }

    /// What `index` gives (`lang.md` 2.10): the address of the cell at `i`
    /// of the array at `at`, `at_cell(at, nat(i))`, as its type says, and a
    /// symbol for the equation. A call whose `i` is not below `n` owes what
    /// it cannot meet, and stops at `index` (`lang.md` 2.15): it gives no
    /// address past the end.
    fn index(&mut self, id: GlobalId, args: &[Value], at: Origin) -> Result<Next, Refusal> {
        let [elem, len, array, index, _] = args else {
            return Err(self.kernel.refuse(at, Why::Arity));
        };
        let count = apart(self.kernel, |kernel| eval::whnf(kernel, len))?;
        let (ValueKind::Nat(count), ValueKind::Integer(_, number)) = (count.kind(), index.kind())
        else {
            return Ok(Next::Stuck(self.waiting(id, args.to_vec())));
        };
        if BigUint::from(*number) >= *count {
            return Ok(Next::Stuck(Stuck::Extern(id)));
        }
        let Some(at_cell) = self.kernel.signature.builtins().at_cell else {
            return Err(self.malformed(at));
        };
        self.tick()?;
        let nat = Value::new(ValueKind::Nat(BigUint::from(*number)));
        let place = vec![elem.clone(), len.clone(), array.clone(), nat];
        let cell = Value::new(ValueKind::Global(at_cell, vec![Elim::App(place)]));
        let same = self.token(at)?;
        Ok(Next::Go(Control::Return(Value::new(ValueKind::Tuple(
            vec![cell, same],
        )))))
    }

    /// Where the arguments of `id` stand, when it is a read or a write of
    /// `memory.lus` (`lang.md` 2.10).
    fn shape(&self, id: GlobalId) -> Option<Shape> {
        let builtins = self.kernel.signature.builtins();
        let id = Some(id);
        let shape = if id == builtins.read {
            Shape::read(0, 1, false)
        } else if id == builtins.move_out {
            Shape::read(0, 1, true)
        } else if id == builtins.write {
            Shape::write(0, 1, 3)
        } else if id == builtins.set {
            Shape::write(0, 1, 4)
        } else if id == builtins.read_at {
            Shape::read(0, 2, false).at_index(1, 5)
        } else if id == builtins.move_out_at {
            Shape::read(0, 2, true).at_index(1, 4)
        } else if id == builtins.write_at {
            Shape::write(0, 2, 8).at_index(1, 4)
        } else if id == builtins.set_at {
            Shape::write(0, 2, 7).at_index(1, 4)
        } else {
            return None;
        };
        Some(shape)
    }

    /// A read or a write of `memory.lus` at a cell of this memory, or at a
    /// cell inside one: one load or one store, and the tokens it gives, or
    /// what `index` gives. `None` when `id` is none of them. At an address
    /// that is no cell of this memory the call is stuck at its extern. At a
    /// path outside what the cell holds, and at a cell that is not full for
    /// a read, the run stops (`lang.md` 2.10, 2.15).
    pub(super) fn memory_call(
        &mut self,
        id: GlobalId,
        args: &[Value],
        at: Origin,
    ) -> Result<Option<Next>, Refusal> {
        if Some(id) == self.kernel.signature.builtins().index {
            return self.index(id, args, at).map(Some);
        }
        let Some(shape) = self.shape(id) else {
            return Ok(None);
        };
        let stuck = |machine: &Self| Ok(Some(Next::Stuck(machine.waiting(id, args.to_vec()))));
        let (Some(ty), Some(place)) = (args.get(shape.ty), args.get(shape.at)) else {
            return Err(self.kernel.refuse(at, Why::Arity));
        };
        let Some(mut place) = self.place_of(place)? else {
            return stuck(self);
        };
        if let Some((len, index)) = shape.index {
            let (Some(len), Some(index)) = (args.get(len), args.get(index)) else {
                return Err(self.kernel.refuse(at, Why::Arity));
            };
            let len = apart(self.kernel, |kernel| eval::whnf(kernel, len))?;
            let ValueKind::Nat(len) = len.kind() else {
                return stuck(self);
            };
            let index = match index.kind() {
                ValueKind::Integer(_, index) => *index,
                _ => return stuck(self),
            };
            // `inside` owes `Lt(nat(i), n)`.
            if BigUint::from(index) >= *len {
                return Ok(Some(Next::Stuck(Stuck::Other)));
            }
            place.steps.push(Source::Element(index));
        }
        self.tick()?;
        let reached = match self.reach(&place)? {
            Ok(reached) => reached,
            Err(stuck) => return Ok(Some(Next::Stuck(stuck))),
        };
        let (cell, path) = (reached.cell, reached.path.as_slice());
        // The cell of a field that mentions others is of the some-type of
        // them and of the field (`lang.md` 2.10).
        if let Some(mentioned) = &reached.mentioned
            && !self.is_some_of(ty, mentioned.len())?
        {
            return Ok(Some(Next::Stuck(Stuck::Other)));
        }
        let done = match shape.value {
            Some(value) => {
                let Some(value) = args.get(value) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                // What such a cell holds is the value of the some-type
                // written, the field.
                let value = match (&reached.mentioned, value.kind()) {
                    (None, _) => value.clone(),
                    (Some(mentioned), ValueKind::Tuple(parts))
                        if parts.len() == mentioned.len() + 1 =>
                    {
                        match parts.last() {
                            Some(field) => field.clone(),
                            None => return Err(self.malformed(at)),
                        }
                    }
                    (Some(_), _) => return Ok(Some(Next::Stuck(self.head(value)))),
                };
                let Some(content) = self.content(&reached.ty, &value)? else {
                    return Ok(Some(Next::Stuck(self.head(&value))));
                };
                match self.memory.put(cell, path, content) {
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
                let content = match self.memory.get(cell, path) {
                    Ok(content) => content.clone(),
                    Err(fault) => return self.fault(fault, at).map(Some),
                };
                let Some(got) = self.load(&content)? else {
                    return Ok(Some(Next::Stuck(Stuck::Other)));
                };
                let got = match &reached.mentioned {
                    None => got,
                    Some(mentioned) => {
                        let mut parts = mentioned.clone();
                        parts.push(got);
                        Value::new(ValueKind::Tuple(parts))
                    }
                };
                let access = if shape.moves {
                    if let Err(fault) = self.memory.put(cell, path, Content::Empty) {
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
            ValueKind::Tuple(done),
        )))))
    }

    /// True when the global `id`, of type `ty`, is a tracked function: it
    /// emits no code (`lang.md` 2.5).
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

    /// What a call of a tracked function of type `ty` on `args` gives: a
    /// token, or a tuple of them when its result is a tuple.
    pub(super) fn tokens(
        &mut self,
        ty: &Value,
        args: &[Value],
        at: Origin,
    ) -> Result<Value, Refusal> {
        let ValueKind::Pi(_, closure, _) = ty.kind() else {
            return self.token(at);
        };
        let result = apart(self.kernel, |kernel| eval::open(kernel, closure, args, at))?;
        self.tokens_of(&result, at)
    }

    /// Tokens of the type `ty`: a token, or a tuple of them when `ty` is a
    /// tuple type. It is what the cut of an access by field gives, bound at
    /// the tuple type of its shell and its pieces (`lang.md` 2.10): nothing
    /// of it is in the program.
    pub(super) fn tokens_of(&mut self, ty: &Value, at: Origin) -> Result<Value, Refusal> {
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return self.token(at);
        };
        let count = eval::binders(self.kernel, telescope, at)?.len();
        let mut fields = Vec::with_capacity(count);
        for _ in 0..count {
            fields.push(self.token(at)?);
        }
        Ok(Value::new(ValueKind::Tuple(fields)))
    }
}
