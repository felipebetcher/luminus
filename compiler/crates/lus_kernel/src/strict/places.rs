//! Addresses inside a cell of the checker's memory (`lang.md` 2.10, 2.15).
//!
//! Each field of a record in a cell is a cell, and each element of an array
//! in a cell. The address of a field is `p.f.ref`, a field step on the
//! address of the record, and the address of an element is what `index`
//! gives, `at_cell(at, nat(i))`. So an address of this memory is a cell and
//! a path of steps below it, each a field or an element at a closed index,
//! and a read or a write there is one of the cell the path ends at.
//!
//! The path is read along the type of the cell. A field step on a cell of a
//! some-type goes through to the fields of its value, as the cut does. The
//! cell of a field whose type mentions other fields holds the field, and a
//! value of it is the some-type of what it mentions and of the field.
//!
//! A step that is not inside what the cell holds stops the run: an index
//! that is not below the length, or a field the record does not have. The
//! program that runs would read outside the cell there.

use std::collections::BTreeSet;

use lus_core::ids::Lvl;
use lus_core::term::{Binder, Written};

use super::{Machine, Stuck, address};
use crate::class::{self, Class4};
use crate::eval::{self, apart};
use crate::memory::{Content, Fault, MAX_SLOTS, Step, Whole};
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Refusal, Why};

/// One step of an address below its cell, as the address writes it.
#[derive(Clone, Copy, Debug)]
pub(super) enum Source {
    /// The field of that number of the record there, through the value of
    /// a some-type.
    Field(u32),
    /// The element at that index of the array there.
    Element(u64),
}

/// An address of this memory: its cell and the steps below it, the first
/// one first.
#[derive(Debug)]
pub(super) struct Place {
    pub(super) cell: Lvl,
    pub(super) steps: Vec<Source>,
}

/// The cell an address names, inside its cell.
pub(super) struct Reached {
    pub(super) cell: Lvl,
    pub(super) path: Vec<Step>,
    /// The type of the cell named.
    pub(super) ty: Value,
    /// The values of what the field named mentions, in order, when it
    /// mentions any (`lang.md` 2.10).
    pub(super) mentioned: Option<Vec<Value>>,
}

/// The last field step of a path: what the type of its cell mentions is
/// read from it.
struct Site {
    /// The type of the cell of the record, in weak head normal form.
    holder: Value,
    /// The number of the field.
    number: usize,
    /// The parameters left out, when the record is the value of a
    /// some-type.
    outs: Vec<Value>,
    /// The fields of the record, as the cell holds them.
    fields: Vec<Value>,
}

/// What a cell holds, read out of the memory before a spread changes it.
enum Found {
    Empty,
    Value(Value),
    /// The value of each field of a record spread, or `None` for one that
    /// holds no value.
    Record(Vec<Option<Value>>),
}

/// What a run does next with a place: go on with a value, or stop.
type Go<T> = Result<Result<T, Stuck>, Refusal>;

/// A count of binders. No telescope is `u32::MAX` long.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

impl Machine<'_, '_, '_> {
    /// The place `value` names, when it is an address of this memory: a
    /// cell, a field of a place, or `at_cell` of a place at a closed index.
    pub(super) fn place_of(&mut self, value: &Value) -> Result<Option<Place>, Refusal> {
        let at_cell = self.kernel.signature.builtins().at_cell;
        let mut steps = Vec::new();
        let mut at = value.clone();
        // Each step goes to a part of the address, so the walk ends.
        loop {
            if let Some(cell) = address(&at) {
                steps.reverse();
                return Ok(Some(Place { cell, steps }));
            }
            let next = match at.kind() {
                ValueKind::FieldAt(record, number) => {
                    steps.push(Source::Field(*number));
                    record.clone()
                }
                ValueKind::Global(id, spine) if Some(*id) == at_cell => {
                    let [Elim::App(args)] = spine.as_slice() else {
                        return Ok(None);
                    };
                    let [_, _, array, index] = args.as_slice() else {
                        return Ok(None);
                    };
                    let index = apart(self.kernel, |kernel| eval::whnf(kernel, index))?;
                    let ValueKind::Nat(index) = index.kind() else {
                        return Ok(None);
                    };
                    // An index no word holds is past every array of this
                    // memory: no cell is there.
                    let Ok(index) = u64::try_from(index) else {
                        return Ok(None);
                    };
                    steps.push(Source::Element(index));
                    array.clone()
                }
                _ => return Ok(None),
            };
            at = next;
        }
    }

    /// What a fault of the memory is to a place: its bound is a limit of the
    /// kernel, and a step outside what the cell holds stops the run.
    fn stop<T>(&self, fault: Fault) -> Go<T> {
        match fault {
            Fault::Limit => Err(self.kernel.refuse(self.at, Why::Limit)),
            Fault::Wrong => Ok(Err(Stuck::Other)),
        }
    }

    /// The cell `place` names: the path to it, read along the type of its
    /// cell, with each value on the way spread into the cells of its fields
    /// or its elements.
    pub(super) fn reach(&mut self, place: &Place) -> Go<Reached> {
        let cell = place.cell;
        let mut ty = match self.memory.ty(cell) {
            Ok(ty) => ty.clone(),
            Err(fault) => return self.stop(fault),
        };
        let mut path = Vec::with_capacity(place.steps.len());
        let mut site = None;
        for step in &place.steps {
            self.tick()?;
            site = None;
            let normal = apart(self.kernel, |kernel| eval::whnf(kernel, &ty))?;
            match *step {
                Source::Element(index) => {
                    let ValueKind::Array(elem, len) = normal.kind() else {
                        return Ok(Err(Stuck::Other));
                    };
                    let len = apart(self.kernel, |kernel| eval::whnf(kernel, len))?;
                    let ValueKind::Nat(len) = len.kind() else {
                        return Ok(Err(Stuck::Other));
                    };
                    // An array no word counts is past the bound on the memory.
                    let len = u64::try_from(len).unwrap_or(u64::MAX);
                    // `index` owes `Lt(nat(i), n)`: the cell is inside the
                    // array (`lang.md` 2.10).
                    if index >= len {
                        return Ok(Err(Stuck::Other));
                    }
                    if let Err(stuck) = self.open_array(cell, &path, elem, len)? {
                        return Ok(Err(stuck));
                    }
                    path.push(Step::Element(index));
                    ty = elem.clone();
                }
                Source::Field(number) => {
                    let mut outs = Vec::new();
                    let mut record = normal.clone();
                    // The cell of a some-type is the cell of its value, and
                    // the parameters left out are no cell (`lang.md` 2.10).
                    if let Some((some, list)) = self.some_type(&normal)? {
                        let values = match self.open_record(cell, &path, Whole::Tuple, &some)? {
                            Ok(values) => values,
                            Err(stuck) => return Ok(Err(stuck)),
                        };
                        let last = list.len() - 1;
                        outs = values.get(..last).unwrap_or(&[]).to_vec();
                        let inner = apart(self.kernel, |kernel| {
                            let inner = eval::binder_type(kernel, &some, &list[last], &outs)?;
                            eval::whnf(kernel, &inner)
                        })?;
                        record = inner;
                        path.push(Step::Field(last));
                    }
                    let Some((whole, telescope)) = self.record_shape(&record) else {
                        return Ok(Err(Stuck::Other));
                    };
                    let fields = match self.open_record(cell, &path, whole, &telescope)? {
                        Ok(fields) => fields,
                        Err(stuck) => return Ok(Err(stuck)),
                    };
                    let number = number as usize;
                    let list = eval::binders(self.kernel, &telescope, self.at)?;
                    let Some(binder) = list.get(number) else {
                        return Ok(Err(Stuck::Other));
                    };
                    let before = fields.get(..number).unwrap_or(&[]);
                    ty = apart(self.kernel, |kernel| {
                        eval::binder_type(kernel, &telescope, binder, before)
                    })?;
                    path.push(Step::Field(number));
                    site = Some(Site {
                        holder: normal,
                        number,
                        outs,
                        fields,
                    });
                }
            }
        }
        let mentioned = match site {
            Some(site) => Some(self.mentioned(&site)?).filter(|values| !values.is_empty()),
            None => None,
        };
        Ok(Ok(Reached {
            cell,
            path,
            ty,
            mentioned,
        }))
    }

    /// True when `ty` is a some-type whose parameters left out are `count`
    /// (`lang.md` 2.3): the type of the cell of a field that mentions that
    /// many others.
    pub(super) fn is_some_of(&mut self, ty: &Value, count: usize) -> Result<bool, Refusal> {
        let normal = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        Ok(self
            .some_type(&normal)?
            .is_some_and(|(_, list)| list.len() == count + 1))
    }

    /// The telescope and the binders of `ty`, in weak head normal form,
    /// when it is a some-type: a tuple type whose last field is the value,
    /// `self`, and whose other fields, the parameters left out, are erased
    /// (`lang.md` 2.3, 2.13).
    fn some_type(&self, ty: &Value) -> Result<Option<(Telescope, Vec<Binder>)>, Refusal> {
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(None);
        };
        let list = eval::binders(self.kernel, telescope, self.at)?;
        let Some((last, left_out)) = list.split_last() else {
            return Ok(None);
        };
        let named = match &telescope.made {
            Some(made) => made.some,
            None => (self.kernel.some_value)(last.name),
        };
        let erased = left_out
            .iter()
            .all(|binder| binder.written == Written::Ghost);
        Ok((named && erased).then(|| (telescope.clone(), list.clone())))
    }

    /// What a record of the type `ty`, in weak head normal form, is made
    /// back into, and its fields: a tuple type, or a `type` of one
    /// constructor that refines no index (`lang.md` 2.10).
    fn record_shape(&self, ty: &Value) -> Option<(Whole, Telescope)> {
        match ty.kind() {
            ValueKind::TupleTy(telescope, _) => Some((Whole::Tuple, telescope.clone())),
            ValueKind::TypeCon(id, args) => {
                let signature = self.kernel.signature;
                let decl = signature.type_con(*id)?;
                let &[only] = decl.ctors.as_slice() else {
                    return None;
                };
                let ctor = signature.ctor(only)?;
                let params = self.kernel.store.telescope_len(decl.params) as usize;
                if !ctor.result_indices.is_empty() || args.len() != params {
                    return None;
                }
                let telescope = Telescope::of_term(Env::new().extend(args), ctor.fields);
                Some((Whole::Ctor(only, args.clone()), telescope))
            }
            _ => None,
        }
    }

    /// True when the field at `at` of `telescope`, after the fields
    /// `earlier`, is in the program: held at `1` or `*`. An erased field and
    /// a `tracked` field occupy no cell (`lang.md` 2.10).
    fn in_program(
        &mut self,
        telescope: &Telescope,
        at: usize,
        earlier: &[Value],
    ) -> Result<bool, Refusal> {
        let list = eval::binders(self.kernel, telescope, self.at)?;
        let Some(binder) = list.get(at) else {
            return Ok(false);
        };
        if binder.written == Written::Ghost {
            return Ok(false);
        }
        let cx = self.cx;
        let class = apart(self.kernel, |kernel| {
            let ty = eval::binder_type(kernel, telescope, binder, earlier)?;
            class::class_of(kernel, cx, &ty)
        })?;
        Ok(!matches!(class, Class4::Zero | Class4::Tracked))
    }

    /// Spreads what the cell at `path` holds into the cells of the fields
    /// of a record made back into `whole`, of the fields `telescope`, and
    /// gives the value of each field. A field that holds nothing has a
    /// symbol of its own for a value: the type of a later field may read
    /// it, and nothing that runs does. A record that is not written yet is
    /// a cell for each field in the program, empty, and a symbol for each
    /// other one: nothing of it is in the program (rule 5 of `lang.md` 1.3).
    fn open_record(
        &mut self,
        cell: Lvl,
        path: &[Step],
        whole: Whole,
        telescope: &Telescope,
    ) -> Go<Vec<Value>> {
        // What the cell holds is read out first: the memory is changed
        // below, and the cells of a record are few.
        let found = match self.memory.get(cell, path) {
            Ok(Content::Empty) => Found::Empty,
            Ok(Content::Value(value)) => Found::Value(value.clone()),
            Ok(Content::Record(_, cells)) => Found::Record(
                cells
                    .iter()
                    .map(|cell| match cell {
                        Content::Value(value) => Some(value.clone()),
                        _ => None,
                    })
                    .collect(),
            ),
            Ok(Content::Array(..)) => return Ok(Err(Stuck::Other)),
            Err(fault) => return self.stop(fault),
        };
        let count = eval::binders(self.kernel, telescope, self.at)?.len();
        let (spread, values) = match found {
            Found::Record(cells) => {
                if cells.len() != count {
                    return Ok(Err(Stuck::Other));
                }
                let mut values = Vec::with_capacity(count);
                for cell in cells {
                    values.push(match cell {
                        Some(value) => value,
                        None => eval::new_value(self.kernel, self.at)?,
                    });
                }
                return Ok(Ok(values));
            }
            Found::Empty => {
                let mut values = Vec::with_capacity(count);
                let mut cells = Vec::with_capacity(count);
                for at in 0..count {
                    let token = eval::new_value(self.kernel, self.at)?;
                    if self.in_program(telescope, at, &values)? {
                        cells.push(Content::Empty);
                    } else {
                        cells.push(Content::Value(token.clone()));
                    }
                    values.push(token);
                }
                (Content::Record(whole, cells), values)
            }
            Found::Value(value) => {
                let (whole, fields) = match (value.kind(), &whole) {
                    (ValueKind::Ctor(ctor, args), Whole::Ctor(only, _)) if ctor == only => {
                        let Some((params, fields)) = eval::ctor_shape(self.kernel, *ctor) else {
                            return Err(self.malformed(self.at));
                        };
                        if fields != count || args.len() != params + fields {
                            return Ok(Err(Stuck::Other));
                        }
                        let (params, fields) = args.split_at(params);
                        (Whole::Ctor(*ctor, params.to_vec()), fields.to_vec())
                    }
                    (ValueKind::Tuple(fields), Whole::Tuple) if fields.len() == count => {
                        (Whole::Tuple, fields.clone())
                    }
                    _ => return Ok(Err(Stuck::Other)),
                };
                let cells = fields.iter().cloned().map(Content::Value).collect();
                (Content::Record(whole, cells), fields)
            }
        };
        if let Err(fault) = self.memory.put(cell, path, spread) {
            return self.stop(fault);
        }
        Ok(Ok(values))
    }

    /// Spreads what the cell at `path` holds into the `len` cells of an
    /// array of `elem`: nothing into cells of nothing, and a list into its
    /// elements, which has `len` of them by its type.
    fn open_array(&mut self, cell: Lvl, path: &[Step], elem: &Value, len: u64) -> Go<()> {
        let list = match self.memory.get(cell, path) {
            Ok(Content::Array(_, cells)) => {
                return Ok(if u64::try_from(cells.len()) == Ok(len) {
                    Ok(())
                } else {
                    Err(Stuck::Other)
                });
            }
            Ok(Content::Empty) => None,
            Ok(Content::Value(list)) => Some(list.clone()),
            Ok(Content::Record(..)) => return Ok(Err(Stuck::Other)),
            Err(fault) => return self.stop(fault),
        };
        let cells = match list {
            None => {
                // An array past the bound on the memory is never made.
                if len > MAX_SLOTS {
                    return Err(self.kernel.refuse(self.at, Why::Limit));
                }
                let count =
                    usize::try_from(len).map_err(|_| self.kernel.refuse(self.at, Why::Limit))?;
                vec![Content::Empty; count]
            }
            Some(list) => {
                let builtins = self.kernel.signature.builtins();
                let (nil, cons) = (builtins.nil, builtins.cons);
                let mut cells = Vec::new();
                let mut rest = list;
                loop {
                    let next = match rest.kind() {
                        ValueKind::Ctor(ctor, args) if Some(*ctor) == cons => {
                            let [_, item, tail] = args.as_slice() else {
                                return Ok(Err(Stuck::Other));
                            };
                            self.tick()?;
                            cells.push(Content::Value(item.clone()));
                            tail.clone()
                        }
                        ValueKind::Ctor(ctor, _) if Some(*ctor) == nil => break,
                        _ => return Ok(Err(Stuck::Other)),
                    };
                    rest = next;
                }
                if u64::try_from(cells.len()) != Ok(len) {
                    return Ok(Err(Stuck::Other));
                }
                cells
            }
        };
        if let Err(fault) = self
            .memory
            .put(cell, path, Content::Array(elem.clone(), cells))
        {
            return self.stop(fault);
        }
        Ok(Ok(()))
    }

    /// The values of what the field of `site` mentions, in order: a field,
    /// or a parameter left out of the type of the record, that occurs in
    /// its type after evaluation with definitions kept folded, directly or
    /// through one that it mentions (`lang.md` 2.10). The parameters left
    /// out come first, then the fields, each in the order of the
    /// declaration. Each is read as a variable of its own.
    fn mentioned(&mut self, site: &Site) -> Result<Vec<Value>, Refusal> {
        let outs = site.outs.len();
        let total = outs + site.fields.len();
        let first = eval::placeholders(self.kernel, count(total), self.at)?;
        let var = |slot: usize| Value::var(Lvl(first.0.saturating_add(count(slot))));
        let mut types = Vec::with_capacity(outs + site.number + 1);
        let mut record = site.holder.clone();
        if outs > 0 {
            let Some((some, list)) = self.some_type(&site.holder)? else {
                return Err(self.malformed(self.at));
            };
            let vars: Vec<Value> = (0..outs).map(var).collect();
            for (slot, binder) in list.iter().take(outs).enumerate() {
                let before = vars.get(..slot).unwrap_or(&[]);
                types.push(apart(self.kernel, |kernel| {
                    eval::binder_type(kernel, &some, binder, before)
                })?);
            }
            let Some(last) = list.last() else {
                return Err(self.malformed(self.at));
            };
            record = apart(self.kernel, |kernel| {
                let inner = eval::binder_type(kernel, &some, last, &vars)?;
                eval::whnf(kernel, &inner)
            })?;
        }
        let Some((_, telescope)) = self.record_shape(&record) else {
            return Err(self.malformed(self.at));
        };
        let vars: Vec<Value> = (outs..total).map(var).collect();
        let list = eval::binders(self.kernel, &telescope, self.at)?;
        // A field mentions only what stands before it.
        for (number, binder) in list.iter().take(site.number + 1).enumerate() {
            let before = vars.get(..number).unwrap_or(&[]);
            types.push(apart(self.kernel, |kernel| {
                eval::binder_type(kernel, &telescope, binder, before)
            })?);
        }
        let range = (first, Lvl(first.0.saturating_add(count(total))));
        let depth = self.cx.depth();
        let mut closed: Vec<BTreeSet<usize>> = Vec::with_capacity(types.len());
        for (slot, ty) in types.iter().enumerate() {
            let mut found = BTreeSet::new();
            crate::forms::occurring(self.kernel, ty, range, depth, &mut found)?;
            let mut all: BTreeSet<usize> = found
                .iter()
                .filter_map(|lvl| lvl.0.checked_sub(first.0))
                .map(|offset| offset as usize)
                .filter(|&mentioned| mentioned < slot)
                .collect();
            for mentioned in all.clone() {
                if let Some(through) = closed.get(mentioned) {
                    all.extend(through.iter().copied());
                }
            }
            closed.push(all);
        }
        let Some(mentioned) = closed.get(outs + site.number) else {
            return Err(self.malformed(self.at));
        };
        let values = mentioned.iter().filter_map(|&slot| {
            if slot < outs {
                site.outs.get(slot).cloned()
            } else {
                site.fields.get(slot - outs).cloned()
            }
        });
        Ok(values.collect())
    }
}
