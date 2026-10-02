//! What the strict evaluator does with memory (`lang.md` 2.10, 2.15): the
//! cell of a local with an address, the arrays `[a, b]` and `[e; n]`, the
//! reads and the writes of `memory.lus`, whole and at an index, and the
//! tokens a tracked function gives.
//!
//! An array that runs is the list of its elements. In a cell it is one cell
//! for each element, so a write at an index changes one of them.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::term::{Form, Range, Term};

use super::{Control, Frame, Kind, Machine, Next, Stuck, address, discard};
use crate::eval::{self, apart};
use crate::memory::{Content, Fault};
use crate::value::{Env, Value, ValueKind};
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

    /// The cell of a local (`lang.md` 2.10): its address, the access to it,
    /// and its frame mark, three symbols. The cell is empty.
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
        Ok(Some(Content::Array(cells)))
    }

    /// The value a read at the type `ty` gives of `content`. `None` when a
    /// cell of it holds nothing.
    fn load(&mut self, ty: &Value, content: &Content) -> Result<Option<Value>, Refusal> {
        let cells = match content {
            Content::Empty => return Ok(None),
            Content::Value(value) => return Ok(Some(value.clone())),
            Content::Array(cells) => cells,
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

    /// A read or a write of `memory.lus` at a cell of this memory: one load
    /// or one store, and the tokens it gives. `None` when `id` is none of
    /// them. At an address that is no cell of this memory the call is stuck
    /// at its extern.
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
        let Some(cell) = address(place) else {
            return stuck(self);
        };
        let index = match shape.index {
            None => None,
            Some((len, index)) => {
                let (Some(len), Some(index)) = (args.get(len), args.get(index)) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                let len = apart(self.kernel, |kernel| eval::whnf(kernel, len))?;
                let ValueKind::Nat(len) = len.kind() else {
                    return stuck(self);
                };
                let index = match index.kind() {
                    ValueKind::U64(index) | ValueKind::Integer(_, index) => *index,
                    _ => return stuck(self),
                };
                // An array no word counts is past the bound on the memory.
                let len = u64::try_from(len).unwrap_or(u64::MAX);
                Some((len, index))
            }
        };
        self.tick()?;
        let done = match shape.value {
            Some(value) => {
                let Some(value) = args.get(value) else {
                    return Err(self.kernel.refuse(at, Why::Arity));
                };
                let Some(content) = self.content(ty, value)? else {
                    return Ok(Some(Next::Stuck(self.head(value))));
                };
                let old = match index {
                    None => self.memory.put(cell, content),
                    Some((len, index)) => self.memory.put_at(cell, len, index, content),
                };
                match old {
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
                let content = match index {
                    None => self.memory.get(cell).cloned(),
                    Some((_, index)) => self.memory.get_at(cell, index),
                };
                let content = match content {
                    Ok(content) => content,
                    Err(fault) => return self.fault(fault, at).map(Some),
                };
                let Some(got) = self.load(ty, &content)? else {
                    return Ok(Some(Next::Stuck(Stuck::Other)));
                };
                let access = if shape.moves {
                    let emptied = match index {
                        None => self.memory.put(cell, Content::Empty),
                        Some((len, index)) => self.memory.put_at(cell, len, index, Content::Empty),
                    };
                    if let Err(fault) = emptied {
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
        Ok(Value::new(ValueKind::Tuple(fields)))
    }
}
