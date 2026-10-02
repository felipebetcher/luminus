//! The rule of lends as a refusal (`lang.md` 4.6, "Alive" and "The rule").
//!
//! A value is alive on a path from where it is made to its last mention at
//! runtime on that path, and a type cites every cell a `Ref` or a `Mut` in it
//! names and every cell the types of its free variables cite. While a live
//! value cites a cell, nobody else writes, moves, consumes or frees that cell
//! or one that overlaps it, and while the value is a writer nobody else reads
//! it either. Cells overlap by prefix, and `x[i]` and `x[j]` are apart only
//! when the two indices are decided apart (`lang.md` 2.10, 3.1).
//!
//! One backward walk over the body of a global does it. Each term is walked
//! with the set of variables that a later term of the path mentions at
//! runtime, so the variables that are alive at a write, a read, a lend or a
//! move are known where it stands. The arguments of a call are in any order
//! (`lang.md` 2.7), so each one sees the mentions of the others, and the
//! lends they make stay in flight until the call. A loop is one statement: a
//! variable made outside it and mentioned in it is alive in all of it
//! (`lang.md` 4.6, "Loops and threads"). A lend of a local never leaves the
//! block that made it (`lang.md` 4.6, "Alive").

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::ids::{Class, FixId, GlobalId, Ix, Lvl, MatchId, Origin, PlaceId, TermId, TypeConId};
use lus_core::term::{BranchData, FixKind, LendKind, PiClass, Place, Range, Term, Written};

use crate::conv::conv;
use crate::eval::{
    binder_type, binders, enter, eval, eval_place, extend_twins, fresh, leave, reducible, whnf,
};
use crate::typing::{Closedness, Context, Local, binding_scale, type_of};
use crate::value::{
    Closure, Elim, Env, MemoryHead, PlaceValue, Telescope, Value, ValueKind, same_index,
};
use crate::{Kernel, Refusal, Why, cells, class};

/// The argument of a `Ptr` that names its allocation, when it has one: past
/// the pointee, the identity and the wholeness. It names an allocation, not
/// a lend, so it cites nothing; a move of the pointer gives it away.
const ALLOCATION: usize = 3;

/// How many times one type former is opened inside itself at new arguments
/// before its arguments are read as a stuck type's.
const NEW_ARGUMENTS: usize = 4;

/// Checks the rule of lends in the body of the global `id`, one of the
/// globals of `cycle`, the cycle of forward declarations it is in. A
/// definition that is erased runs nothing and lends nothing.
pub fn check_lends(kernel: &mut Kernel, id: GlobalId, cycle: &[GlobalId]) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_body(kernel, id, cycle);
    kernel.cache.clear();
    checked
}

fn check_body(kernel: &mut Kernel, id: GlobalId, cycle: &[GlobalId]) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(body) = decl.body else {
        return Ok(());
    };
    // An erased definition and a tracked function run nothing, so no cell is
    // read or written in them (`lang.md` 1.2).
    let runs = matches!(
        kernel.info.erased.get(id.index() as usize),
        Some(lus_core::check::Kind::Runs) | None
    );
    if !runs || kernel.signature.is_ghost(id) {
        return Ok(());
    }
    let mut walk = Walk {
        kernel,
        wholes: BTreeMap::new(),
        callers: Vec::new(),
        cycle: cycle.to_vec(),
        body: Body {
            tails: BTreeSet::new(),
            base: Lvl(0),
            global: false,
            itself: None,
        },
    };
    walk.go(&Scope::default(), body, &Live::default(), Lvl(0), true)
        .map(|_| ())
}

// ---- cells cited ----------------------------------------------------------------

/// One cell a type names, and whether it names it as a writer.
#[derive(Clone, Debug)]
struct Cite {
    place: PlaceValue,
    writer: bool,
}

/// What the type of a variable cites, shared.
type Cites = Rc<Vec<Cite>>;

/// What is alive at a point: the variables a later term of the path mentions
/// at runtime, and the cells the values in flight cite, which are the
/// arguments of the call around the point that are already made.
#[derive(Clone, Default)]
struct Live {
    vars: BTreeSet<Lvl>,
    held: Vec<Cite>,
    /// The cells the other fields of a record being built cite. The record
    /// takes a pointer moved into it with its allocation, so a move into it
    /// frees nothing a lend beside it names (`lang.md` 4.6, "A lend into the
    /// same value").
    into: Vec<Cite>,
}

/// The locals in scope for the walk: the context typing reads, what the type
/// of each cites, the level the block of each starts at, the cell of the
/// scrutinee each field a branch binds stands for, the lend variables each
/// lend was lent on from, and the loops the walk is inside, each by the level
/// of its name and the level its state starts at.
#[derive(Clone, Default)]
struct Scope {
    cx: Context,
    cites: Vec<Cites>,
    written: Vec<Written>,
    starts: Vec<Lvl>,
    aliases: Vec<Option<PlaceValue>>,
    lent_from: Vec<Rc<Vec<Lvl>>>,
    loops: Vec<(Lvl, Lvl)>,
}

/// What a new local of a scope carries besides its context entry.
struct Entry {
    cites: Vec<Cite>,
    written: Written,
    start: Lvl,
    alias: Option<PlaceValue>,
    lent_from: Vec<Lvl>,
}

impl Scope {
    fn depth(&self) -> Lvl {
        self.cx.depth()
    }

    fn level(&self, ix: Ix) -> Option<Lvl> {
        Lvl::of_index(self.depth(), ix)
    }

    fn cites_of(&self, lvl: Lvl) -> Cites {
        match self.cites.get(lvl.0 as usize) {
            Some(cites) => cites.clone(),
            None => Rc::new(Vec::new()),
        }
    }

    fn with(&self, cx: Context, entry: Entry) -> Scope {
        let mut list = self.cites.clone();
        list.push(Rc::new(entry.cites));
        let mut marks = self.written.clone();
        marks.push(entry.written);
        let mut starts = self.starts.clone();
        starts.push(entry.start);
        let mut aliases = self.aliases.clone();
        aliases.push(entry.alias);
        let mut lent_from = self.lent_from.clone();
        lent_from.push(Rc::new(entry.lent_from));
        Scope {
            cx,
            cites: list,
            written: marks,
            starts,
            aliases,
            lent_from,
            loops: self.loops.clone(),
        }
    }

    /// The variables an access through `head` goes through: `head` and every
    /// lend variable it was lent on from. A lend lent on from `w` is used in
    /// `w`'s stead while it lives, so what goes through it goes through `w`
    /// too (`lang.md` 4.6, "Passing a lend on").
    fn through(&self, head: Option<Lvl>) -> Vec<Lvl> {
        let Some(head) = head else {
            return Vec::new();
        };
        let mut out = vec![head];
        if let Some(from) = self.lent_from.get(head.0 as usize) {
            out.extend(from.iter().copied());
        }
        out
    }

    /// The level the block of the local `lvl` starts at.
    fn start_of(&self, lvl: Lvl) -> Lvl {
        self.starts.get(lvl.0 as usize).copied().unwrap_or(lvl)
    }

    /// The place with the field a branch bound at its root read as the cell of
    /// the scrutinee it stands for, so that the two overlap.
    fn resolve(&self, place: &PlaceValue) -> PlaceValue {
        let (root, steps) = flatten(place);
        if let Root::Local(lvl) = root
            && let Some(Some(alias)) = self.aliases.get(lvl.0 as usize)
        {
            return rebuild(self.resolve(alias), &steps);
        }
        place.clone()
    }
}

/// The steps of a place from its root.
#[derive(Clone, Debug)]
enum Step {
    Proj(u32),
    Index(Value),
    Val,
}

/// What a place starts from.
#[derive(Clone, Debug)]
enum Root {
    Local(Lvl),
    Named(Value),
    Static,
}

/// A place as its root and the steps from it.
fn flatten(place: &PlaceValue) -> (Root, Vec<Step>) {
    let mut steps = Vec::new();
    let mut at = place;
    let root = loop {
        at = match at {
            PlaceValue::Cell(lvl) => break Root::Local(*lvl),
            PlaceValue::Abstract(value) | PlaceValue::Term(value) => {
                break Root::Named(value.clone());
            }
            PlaceValue::Static => break Root::Static,
            PlaceValue::Val(inner) => {
                steps.push(Step::Val);
                inner
            }
            PlaceValue::Proj(inner, field) => {
                steps.push(Step::Proj(*field));
                inner
            }
            PlaceValue::Index(inner, index) => {
                steps.push(Step::Index(index.clone()));
                inner
            }
        };
    };
    steps.reverse();
    (root, steps)
}

/// The content of a cell, as the type of a later field reads an earlier one.
fn in_memory(cell: &PlaceValue) -> Value {
    Value::new(ValueKind::Memory(
        MemoryHead::Read(cell.clone()),
        Vec::new(),
    ))
}

/// The place reached from `root` by `steps`.
fn rebuild(root: PlaceValue, steps: &[Step]) -> PlaceValue {
    let mut place = root;
    for step in steps {
        place = match step {
            Step::Proj(field) => PlaceValue::Proj(Rc::new(place), *field),
            Step::Index(index) => PlaceValue::Index(Rc::new(place), index.clone()),
            Step::Val => PlaceValue::Val(Rc::new(place)),
        };
    }
    place
}

/// Every variable of a level below `depth` that a value mentions, and every
/// cell it names as a lend. A function type cites nothing: a lambda captures
/// no lend (`lang.md` 4.6).
struct Collector<'s> {
    scope: &'s Scope,
    depth: u32,
    out: Vec<Cite>,
    /// The type formers whose fields are being read, each with its
    /// arguments, so that a type that holds itself is opened once on a path.
    opened: Vec<(TypeConId, Vec<Value>)>,
    /// The levels that stand for the parameters and fields of a type former
    /// being read, which name no local of the scope.
    hidden: Vec<(u32, u32)>,
    /// The local functions whose body is being read as a stuck type's, so
    /// that a call of itself in it is read as its arguments.
    fixes: Vec<FixId>,
    /// Whether a stuck type is read for the allocations a move of a value
    /// of it gives away, not for the cells it cites.
    freeing: bool,
}

/// The variables a field's type is read under: the parameters of its type
/// former, then the fields before it, from the level `base`, and the cell of
/// the record when it is known.
struct Frame<'v> {
    base: u32,
    params: &'v [Value],
    fields: u32,
    at: Option<PlaceValue>,
}

impl Collector<'_> {
    fn new(scope: &Scope) -> Collector<'_> {
        Collector {
            scope,
            depth: scope.depth().0,
            out: Vec::new(),
            opened: Vec::new(),
            hidden: Vec::new(),
            fixes: Vec::new(),
            freeing: false,
        }
    }

    /// What a value cites. `at` is the cell the value stands in when it is
    /// known, so that a field of a record there that lends an earlier field
    /// names that field's cell.
    fn value(
        &mut self,
        kernel: &mut Kernel,
        value: &Value,
        at: Option<&PlaceValue>,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        if *budget == 0 {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        *budget -= 1;
        // A call that unfolds is read unfolded, unless it only unfolds to a
        // `match` stuck on a variable: a type function that recurses on a
        // variable would unfold without end, so it is read as it stands.
        if reducible(kernel, value) {
            let unfolded = whnf(kernel, value)?;
            if is_stuck(&unfolded) {
                return self.stuck(kernel, value, budget);
            }
            // A machine operation on a variable, `nat(n)`, is its own normal
            // form: it is read as it stands, not unfolded again.
            if !reducible(kernel, &unfolded) {
                return self.value(kernel, &unfolded, at, budget);
            }
            return self.shape(kernel, &unfolded, at, budget);
        }
        self.shape(kernel, value, at, budget)
    }

    /// What a value cites, read by its head as it stands.
    fn shape(
        &mut self,
        kernel: &mut Kernel,
        value: &Value,
        at: Option<&PlaceValue>,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        if is_stuck(value)
            || matches!(value.kind(), ValueKind::Fix(_, _, spine) if !spine.is_empty())
        {
            return self.stuck(kernel, value, budget);
        }
        match value.kind() {
            ValueKind::Ref(held, place) | ValueKind::Mut(held, place) => {
                let writer = matches!(value.kind(), ValueKind::Mut(..));
                self.cell(kernel, place, writer, budget)?;
                self.value(kernel, held, Some(place), budget)?;
            }
            ValueKind::Lent(kind, place) => {
                self.cell(kernel, place, *kind == LendKind::Mut, budget)?;
            }
            ValueKind::Var(lvl, spine) => {
                self.level(*lvl);
                self.spine(kernel, spine, budget)?;
            }
            // What a pointer points to stands in the cell behind it.
            ValueKind::Global(id, spine) if Some(*id) == kernel.signature.builtins().ptr => {
                let behind = at.map(|place| PlaceValue::Val(Rc::new(place.clone())));
                for elim in spine {
                    if let Elim::App(args) = elim {
                        for (arg, number) in args.iter().zip(0u32..) {
                            let cell = if number == 0 { behind.as_ref() } else { None };
                            self.value(kernel, arg, cell, budget)?;
                        }
                    }
                }
            }
            ValueKind::Global(_, spine) => self.spine(kernel, spine, budget)?,
            // The arguments of a type former are erased: a reader given as
            // one locks nothing, and what the runtime fields hold under them
            // is what a value of the type cites (`lang.md` 2.10, "A type that
            // holds a lend").
            ValueKind::TypeCon(id, args) => self.fields(kernel, *id, args, at, budget)?,
            ValueKind::Ctor(_, args) | ValueKind::Tuple(args) => {
                for arg in args {
                    self.value(kernel, arg, None, budget)?;
                }
            }
            ValueKind::Array(elem, len) => {
                // A variable no local names is decided apart from no index, so
                // the element it stands for is any of them.
                let any = Value::var(Lvl(self.depth.saturating_add(1 << 22)));
                let element = at.map(|place| PlaceValue::Index(Rc::new(place.clone()), any));
                self.value(kernel, elem, element.as_ref(), budget)?;
                self.value(kernel, len, None, budget)?;
            }
            ValueKind::TupleTy(telescope, _) => self.telescope(kernel, telescope, at, budget)?,
            ValueKind::Place(place) => {
                for part in place.values() {
                    self.value(kernel, &part, None, budget)?;
                }
            }
            ValueKind::Decided(_, spine) | ValueKind::Fix(_, _, spine) => {
                self.spine(kernel, spine, budget)?;
            }
            // An address is a value and lends no cell: the right to use it
            // is a token (`lang.md` 2.10).
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) => {
                self.value(kernel, at, None, budget)?;
            }
            ValueKind::Pi(..)
            | ValueKind::Lam(..)
            | ValueKind::Sort(..)
            | ValueKind::Nat(_)
            | ValueKind::U64(_)
            | ValueKind::Str(_)
            | ValueKind::Part(..)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_)
            | ValueKind::Memory(..) => {}
        }
        Ok(())
    }

    /// What a type stuck on a `match` cites, read as it stands and never
    /// unfolded: every place a value in it names, as a writer since nothing
    /// says how the type uses it, every lend written in it or in a branch of
    /// a `match` in it, and every cell the types of the variables in it
    /// cite. A call in it is read as its arguments, and the body of a local
    /// function once, its parameters left unknown (`lang.md` 4.6, "Alive").
    fn stuck(
        &mut self,
        kernel: &mut Kernel,
        value: &Value,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        if *budget == 0 {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        *budget -= 1;
        match value.kind() {
            // What a move gives away is an allocation, never a lent cell.
            ValueKind::Ref(held, _) | ValueKind::Mut(held, _) if self.freeing => {
                self.stuck(kernel, held, budget)?;
            }
            ValueKind::Lent(..) if self.freeing => {}
            ValueKind::Place(place) if self.freeing => self.out.push(Cite {
                place: place.clone(),
                writer: true,
            }),
            ValueKind::Ref(held, place) | ValueKind::Mut(held, place) => {
                let writer = matches!(value.kind(), ValueKind::Mut(..));
                self.cell(kernel, place, writer, budget)?;
                self.stuck(kernel, held, budget)?;
            }
            ValueKind::Lent(_, place) | ValueKind::Place(place) => {
                self.cell(kernel, place, true, budget)?;
            }
            ValueKind::Var(lvl, spine) => {
                if !self.freeing {
                    self.level(*lvl);
                }
                if self.names_a_place(kernel, *lvl)? {
                    let place = PlaceValue::Abstract(Value::var(*lvl));
                    if self.freeing {
                        self.out.push(Cite {
                            place,
                            writer: true,
                        });
                    } else {
                        self.cell(kernel, &place, true, budget)?;
                    }
                }
                self.stuck_spine(kernel, Some(*lvl), spine, false, budget)?;
            }
            ValueKind::Global(id, spine) => {
                // A pointer's allocation names no lend, and is what a move of
                // the pointer gives away.
                let pointer = Some(*id) == kernel.signature.builtins().ptr && !self.freeing;
                self.stuck_spine(kernel, None, spine, pointer, budget)?;
            }
            ValueKind::Decided(_, spine) => {
                self.stuck_spine(kernel, None, spine, false, budget)?;
            }
            ValueKind::Fix(id, env, spine) => {
                self.fix_body(kernel, *id, env, budget)?;
                self.stuck_spine(kernel, None, spine, false, budget)?;
            }
            ValueKind::Memory(head, spine) => {
                let place = match head {
                    MemoryHead::Val(place)
                    | MemoryHead::Read(place)
                    | MemoryHead::ValAt(place, _)
                    | MemoryHead::ReadAt(place, _)
                    | MemoryHead::Write(place, _) => place,
                };
                for part in place.values() {
                    self.stuck(kernel, &part, budget)?;
                }
                self.stuck_spine(kernel, None, spine, false, budget)?;
            }
            ValueKind::TypeCon(_, args) | ValueKind::Ctor(_, args) | ValueKind::Tuple(args) => {
                for arg in args {
                    self.stuck(kernel, arg, budget)?;
                }
            }
            ValueKind::Array(elem, len) => {
                self.stuck(kernel, elem, budget)?;
                self.stuck(kernel, len, budget)?;
            }
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(kernel, telescope, Origin::CHECKER)?;
                let vars = fresh(Lvl(self.depth.saturating_add(1 << 21)), list.len());
                for (number, binder) in list.iter().enumerate() {
                    let earlier = vars.get(..number).unwrap_or(&[]);
                    let ty = binder_type(kernel, telescope, binder, earlier)?;
                    self.stuck(kernel, &ty, budget)?;
                }
            }
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) => self.stuck(kernel, at, budget)?,
            // A function type cites no cell: a lambda captures no lend.
            ValueKind::Pi(..)
            | ValueKind::Lam(..)
            | ValueKind::Sort(..)
            | ValueKind::Nat(_)
            | ValueKind::U64(_)
            | ValueKind::Str(_)
            | ValueKind::Part(..)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_) => {}
        }
        Ok(())
    }

    /// What the eliminations waiting on a stuck value cite: every argument
    /// but a pointer's allocation, and the value of every branch of a
    /// `match`, each read as it stands.
    fn stuck_spine(
        &mut self,
        kernel: &mut Kernel,
        head: Option<Lvl>,
        spine: &[Elim],
        pointer: bool,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        for (number, elim) in spine.iter().enumerate() {
            match elim {
                Elim::App(args) => {
                    for (at, arg) in args.iter().enumerate() {
                        if pointer && at == ALLOCATION {
                            continue;
                        }
                        self.stuck(kernel, arg, budget)?;
                    }
                }
                Elim::Match(id, env) => {
                    let head = if number == 0 { head } else { None };
                    let waited = number.saturating_add(1);
                    for body in self.branch_values(kernel, head, waited, *id, env)? {
                        self.stuck(kernel, &body, budget)?;
                    }
                }
                Elim::Proj(_) => {}
            }
        }
        Ok(())
    }

    /// The body of a local function read once, its parameters left unknown
    /// and a call of itself read as its arguments: a place of a local around
    /// it that it names is cited, not only the values it is given.
    fn fix_body(
        &mut self,
        kernel: &mut Kernel,
        id: FixId,
        env: &Env,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        if self.fixes.contains(&id) {
            return Ok(());
        }
        let store = kernel.store;
        let Some(data) = store.fix_data(id) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let Some(list) = store.telescope(data.telescope) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let list = list.to_vec();
        let vars = fresh(Lvl(self.depth.saturating_add(1 << 21)), list.len());
        let inner = extend_twins(kernel, env, &list, &vars, Origin::CHECKER)?;
        let itself = Value::new(ValueKind::Fix(id, env.clone(), Vec::new()));
        self.fixes.push(id);
        let done = eval(kernel, &inner.push(itself), data.body)
            .and_then(|body| self.stuck(kernel, &body, budget));
        self.fixes.pop();
        done
    }

    /// Whether the local at `lvl` is of type `Place`: such a variable stands
    /// for a cell of the caller's or an allocation.
    fn names_a_place(&mut self, kernel: &mut Kernel, lvl: Lvl) -> Result<bool, Refusal> {
        let Some(place) = kernel.signature.builtins().place else {
            return Ok(false);
        };
        let hidden = self
            .hidden
            .iter()
            .any(|(from, to)| (*from..*to).contains(&lvl.0));
        if lvl.0 >= self.depth || hidden {
            return Ok(false);
        }
        let Some(local) = self.scope.cx.at_level(lvl) else {
            return Ok(false);
        };
        let ty = local.ty.clone();
        Ok(matches!(
            whnf(kernel, &ty)?.kind(),
            ValueKind::Global(id, spine) if *id == place && spine.is_empty()
        ))
    }

    fn spine(
        &mut self,
        kernel: &mut Kernel,
        spine: &[Elim],
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        for elim in spine {
            if let Elim::App(args) = elim {
                for arg in args {
                    self.value(kernel, arg, None, budget)?;
                }
            }
        }
        Ok(())
    }

    /// A tuple type: the types of its runtime fields, each read with a
    /// variable for each binder before it. A field that lends an earlier one
    /// names that field's cell in the tuple (`lang.md` 4.6, "A lend into the
    /// same value").
    fn telescope(
        &mut self,
        kernel: &mut Kernel,
        telescope: &Telescope,
        at: Option<&PlaceValue>,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        // An earlier field's place names the variable standing for it, so the
        // frame starts at the first of them.
        let base = self.depth.saturating_add(1 << 20);
        let vars = fresh(Lvl(base), list.len());
        let frame = Frame {
            base,
            params: &[],
            fields: u32::try_from(list.len()).unwrap_or(u32::MAX),
            at: at.cloned(),
        };
        for ((number, binder), field) in list.iter().enumerate().zip(0u32..) {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let ty = binder_type(kernel, telescope, binder, earlier)?;
            // A ghost field holds no lend at runtime and locks nothing.
            if binder.written == Written::Ghost {
                continue;
            }
            let cell = at.map(|place| PlaceValue::Proj(Rc::new(place.clone()), field));
            self.field(kernel, &ty, cell.as_ref(), &frame, budget)?;
        }
        Ok(())
    }

    /// The runtime fields of every constructor of the type former `id` at
    /// `args`: a value of the type holds them, so it cites what their types
    /// name under the arguments (`lang.md` 2.10, "A type that holds a lend").
    fn fields(
        &mut self,
        kernel: &mut Kernel,
        id: TypeConId,
        args: &[Value],
        at: Option<&PlaceValue>,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        // The same type former at the same arguments holds itself, and it
        // cites what its opening further out cites. At other arguments it is
        // another type, whose fields may hold other lends (`lang.md` 2.10, "A
        // type that holds a lend").
        let depth = Lvl(self.depth);
        if met_again(kernel, depth, &self.opened, id, args)? {
            return Ok(());
        }
        // A type that holds itself at ever new arguments would be opened
        // without end: past a few openings, its arguments are read as a
        // stuck type's.
        if self.opened.iter().filter(|(other, _)| *other == id).count() >= NEW_ARGUMENTS {
            for arg in args {
                self.stuck(kernel, arg, budget)?;
            }
            return Ok(());
        }
        let store = kernel.store;
        let signature = kernel.signature;
        let Some(decl) = signature.type_con(id) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let count = store.telescope_len(decl.params) as usize;
        let params: Vec<Value> = args.iter().take(count).cloned().collect();
        let env = self.scope.cx.env().clone();
        self.opened.push((id, args.to_vec()));
        for &ctor in &decl.ctors {
            let Some(list) = signature.ctor(ctor).and_then(|c| store.telescope(c.fields)) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let frame = Frame {
                base: env.len(),
                params: &params,
                fields: u32::try_from(list.len()).unwrap_or(u32::MAX),
                at: at.cloned(),
            };
            let vars = fresh(Lvl(self.depth.saturating_add(1 << 20)), list.len());
            let mut values = params.clone();
            for ((binder, var), field) in list.iter().zip(vars).zip(0u32..) {
                let ty = eval(kernel, &env.extend(&values), binder.ty)?;
                values.push(var);
                if binder.written == Written::Ghost {
                    continue;
                }
                let cell = at.map(|place| PlaceValue::Proj(Rc::new(place.clone()), field));
                self.field(kernel, &ty, cell.as_ref(), &frame, budget)?;
            }
        }
        self.opened.pop();
        Ok(())
    }

    /// What the type of one field cites, with the variables of its frame
    /// read back.
    fn field(
        &mut self,
        kernel: &mut Kernel,
        ty: &Value,
        cell: Option<&PlaceValue>,
        frame: &Frame,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        let start = self.out.len();
        let span = u32::try_from(frame.params.len())
            .unwrap_or(u32::MAX)
            .saturating_add(frame.fields);
        self.hidden
            .push((frame.base, frame.base.saturating_add(span)));
        let found = self.value(kernel, ty, cell, budget);
        self.hidden.pop();
        found?;
        for cite in self.out.split_off(start) {
            if let Some(cite) = self.read_back(kernel, cite, frame)? {
                self.out.push(cite);
            }
        }
        Ok(())
    }

    /// A cell a field's type names, read back from the variables of the
    /// frame: a parameter as the argument it stands for, an earlier field as
    /// its cell in the record. A lend of a cell an earlier field holds inline
    /// is refused unless the record stays in the heap, since a move of the
    /// record would leave the lend at the old place; one behind a pointer the
    /// record owns names the allocation, which the record takes with it
    /// (`lang.md` 4.6, "A lend into the same value"). A cell of a record
    /// whose place is not known, or of a value no local names, is named by
    /// nobody else and is left out.
    fn read_back(
        &mut self,
        kernel: &mut Kernel,
        cite: Cite,
        frame: &Frame,
    ) -> Result<Option<Cite>, Refusal> {
        let (root, steps) = flatten(&cite.place);
        let Root::Local(lvl) = root else {
            return Ok(Some(cite));
        };
        let Some(number) = lvl.0.checked_sub(frame.base) else {
            return Ok(Some(cite));
        };
        let params = u32::try_from(frame.params.len()).unwrap_or(u32::MAX);
        let root = if let Some(arg) = frame.params.get(number as usize) {
            let arg = whnf(kernel, arg)?;
            match arg.kind() {
                ValueKind::Var(var, spine) if spine.is_empty() && var.0 < self.depth => {
                    PlaceValue::Cell(*var)
                }
                ValueKind::Lent(_, target) => target.clone(),
                ValueKind::Place(place) => place.clone(),
                _ => return Ok(None),
            }
        } else if let Some(field) = number.checked_sub(params).filter(|n| *n < frame.fields) {
            let inline = steps.iter().all(|step| !matches!(step, Step::Val));
            let in_heap = frame.at.as_ref().is_some_and(|place| {
                flatten(place)
                    .1
                    .iter()
                    .any(|step| matches!(step, Step::Val))
            });
            if inline && !in_heap {
                return Err(kernel.refuse(Origin::CHECKER, Why::LendScope));
            }
            match &frame.at {
                Some(place) => PlaceValue::Proj(Rc::new(place.clone()), field),
                None => return Ok(None),
            }
        } else {
            return Ok(None);
        };
        let place = self.scope.cx.env().resolve(&rebuild(root, &steps));
        Ok(Some(Cite {
            place,
            writer: cite.writer,
        }))
    }

    /// The cells the type of a variable cites, when it is in scope.
    fn level(&mut self, lvl: Lvl) {
        let hidden = self
            .hidden
            .iter()
            .any(|(from, to)| (*from..*to).contains(&lvl.0));
        if lvl.0 < self.depth && !hidden {
            for cite in self.scope.cites_of(lvl).iter() {
                self.out.push(cite.clone());
            }
        }
    }

    /// A lend of `place`: the cell, and what the root of the cell cites. A
    /// place that a stuck `match` stands for cites every place its branches
    /// name, since it is one of them when it runs.
    fn cell(
        &mut self,
        kernel: &mut Kernel,
        place: &PlaceValue,
        writer: bool,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        if *budget == 0 {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        *budget -= 1;
        self.out.push(Cite {
            place: place.clone(),
            writer,
        });
        match flatten(place) {
            (Root::Local(lvl), _) => self.level(lvl),
            (Root::Named(stuck), steps) => {
                for branch in self.branch_places(kernel, &stuck)? {
                    self.cell(kernel, &rebuild(branch, &steps), writer, budget)?;
                }
            }
            (Root::Static, _) => {}
        }
        for part in place.values() {
            self.value(kernel, &part, None, budget)?;
        }
        Ok(())
    }

    /// The places the branches of the `match` a place waits on name, each
    /// branch read with a variable for each of its binders. A variable of
    /// those names no cell of the scope, so a place rooted at one is left
    /// out.
    fn branch_places(
        &mut self,
        kernel: &mut Kernel,
        stuck: &Value,
    ) -> Result<Vec<PlaceValue>, Refusal> {
        let stuck = whnf(kernel, stuck)?;
        let (head, spine) = match stuck.kind() {
            ValueKind::Var(lvl, spine) => (Some(*lvl), spine),
            ValueKind::Global(_, spine)
            | ValueKind::Decided(_, spine)
            | ValueKind::Fix(_, _, spine) => (None, spine),
            _ => return Ok(Vec::new()),
        };
        let Some(Elim::Match(id, env)) = spine.last() else {
            return Ok(Vec::new());
        };
        let bodies = self.branch_values(kernel, head, spine.len(), *id, env)?;
        let mut out = Vec::new();
        for body in bodies {
            let body = whnf(kernel, &body)?;
            let place = match body.kind() {
                ValueKind::Place(place) => place.clone(),
                _ => PlaceValue::Term(body.clone()),
            };
            let phantom_root = match flatten(&place).0 {
                Root::Local(lvl) => lvl.0 >= self.depth,
                Root::Named(value) => {
                    matches!(value.kind(), ValueKind::Var(lvl, _) if lvl.0 >= self.depth)
                }
                Root::Static => false,
            };
            if !phantom_root {
                out.push(place);
            }
        }
        Ok(out)
    }

    /// The value of each branch of the `match` `id` waiting under `env`,
    /// each read with a variable for each of its binders, which names no
    /// cell of the scope. `head` is the variable the `match` waits on, when
    /// it is the last of `spine` eliminations on it, so that a tuple's fields
    /// are counted off the variable's type.
    fn branch_values(
        &mut self,
        kernel: &mut Kernel,
        head: Option<Lvl>,
        spine: usize,
        id: MatchId,
        env: &Env,
    ) -> Result<Vec<Value>, Refusal> {
        let store = kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let phantom = Lvl(self.depth.saturating_add(1 << 21));
        let mut bodies = Vec::new();
        for branch in store.branches(data.branches) {
            let fields = match branch.ctor {
                Some(ctor) => match crate::eval::ctor_shape(kernel, ctor) {
                    Some((_, fields)) => fields,
                    None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
                },
                None => self.tuple_fields(kernel, head, spine)?,
            };
            let count = fields.saturating_add(store.telescope_len(branch.hypotheses) as usize);
            let vars = fresh(phantom, count);
            bodies.push(eval(kernel, &env.extend(&vars), branch.body)?);
        }
        if let Some(default) = data.default {
            bodies.push(eval(kernel, env, default)?);
        }
        Ok(bodies)
    }

    /// The number of fields of the tuple a stuck `match` takes apart: a
    /// variable of the scope, read off its type.
    fn tuple_fields(
        &mut self,
        kernel: &mut Kernel,
        head: Option<Lvl>,
        spine: usize,
    ) -> Result<usize, Refusal> {
        let ty = match head {
            Some(lvl) if spine == 1 => self.scope.cx.at_level(lvl).map(|local| local.ty.clone()),
            _ => None,
        };
        let Some(ty) = ty else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        };
        match whnf(kernel, &ty)?.kind() {
            ValueKind::TupleTy(telescope, _) => {
                Ok(binders(kernel, telescope, Origin::CHECKER)?.len())
            }
            _ => Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
        }
    }
}

/// Whether a value is stuck on a `match` that waits on it.
fn is_stuck(value: &Value) -> bool {
    match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine)
        | ValueKind::Decided(_, spine)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Memory(_, spine) => spine.iter().any(|elim| matches!(elim, Elim::Match(..))),
        _ => false,
    }
}

/// Raises each count of `most` to the one of `other`.
fn most_of(most: &mut BTreeMap<Lvl, u32>, other: &BTreeMap<Lvl, u32>) {
    for (lvl, count) in other {
        let known = most.entry(*lvl).or_insert(0);
        *known = (*known).max(*count);
    }
}

/// The refusal placed at `at` when it was found at no place of the text.
fn placed(mut refusal: Refusal, at: Origin) -> Refusal {
    if refusal.origin.is_checker() {
        refusal.origin = at;
    }
    refusal
}

/// True when the type former `id` at `args` is already open on the path
/// `opened`: the same former at arguments that convert. The arguments are
/// compared under a depth past every variable the walk makes up, and the
/// equalities of universe levels the comparison finds are dropped, since
/// they only ask whether the two are one type and bind nothing.
fn met_again(
    kernel: &mut Kernel,
    depth: Lvl,
    opened: &[(TypeConId, Vec<Value>)],
    id: TypeConId,
    args: &[Value],
) -> Result<bool, Refusal> {
    let depth = Lvl(depth.0.saturating_add(1 << 24));
    for (known, known_args) in opened {
        if *known != id || known_args.len() != args.len() {
            continue;
        }
        let mark = kernel.cache.levels.len();
        kernel.cache.conv_nesting = kernel.cache.conv_nesting.saturating_add(1);
        let mut same = Ok(true);
        for (one, other) in known_args.iter().zip(args) {
            same = conv(kernel, depth, one, other);
            if !matches!(same, Ok(true)) {
                break;
            }
        }
        kernel.cache.conv_nesting = kernel.cache.conv_nesting.saturating_sub(1);
        kernel.cache.levels.truncate(mark);
        if same? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when a cell is a local of the block that starts at level `base`: it
/// is rooted at a variable of that level or a later one, and no pointer is
/// followed on the way, since what a pointer points to lives in the heap.
fn local_cell(place: &PlaceValue, base: Lvl) -> bool {
    match flatten(place) {
        (Root::Local(lvl), steps) => {
            lvl >= base && steps.iter().all(|step| !matches!(step, Step::Val))
        }
        _ => false,
    }
}

// ---- accesses -----------------------------------------------------------------

/// How an access touches a cell.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Read,
    Write,
    Move,
    Free,
}

/// One access to a cell, and the variables it goes through: the one that
/// heads its place and those that one was lent on from. A write through a
/// writer is the writer's own.
struct Access {
    place: PlaceValue,
    kind: Kind,
    via: Vec<Lvl>,
    at: Origin,
}

/// What a scrutinee or the base of a projection is.
enum Path {
    Var(Lvl, Vec<u32>),
    Global,
    Other,
}

struct Walk<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    /// How many times each writer in scope is used whole on the path the
    /// walk has come along, which is the rest of the body.
    wholes: BTreeMap<Lvl, u32>,
    /// The cells the `Mut` parameters of the function the walk stands in
    /// lend: they are the caller's, so the body neither frees nor stores
    /// them (`lang.md` 4.6, "The body").
    callers: Vec<PlaceValue>,
    /// The globals of the cycle of forward declarations the global checked is
    /// in, itself included.
    cycle: Vec<GlobalId>,
    /// The body of the function the walk stands in.
    body: Body,
}

/// The body of a function, for its tail calls: a call in tail position of
/// the global itself, of another global of its cycle, or of the local
/// function itself, is a jump that reuses the frame (`lang.md` 5).
#[derive(Clone)]
struct Body {
    /// The terms in tail position.
    tails: BTreeSet<TermId>,
    /// The level the locals of the frame start at.
    base: Lvl,
    /// Whether the body is the global's own, so that a call of a global of
    /// its cycle is a jump.
    global: bool,
    /// The level of the name a local function calls itself by.
    itself: Option<Lvl>,
}

/// The terms in tail position of a body: its last term, through the body of
/// each binding, each branch of a `match`, and the body of a loop that is
/// itself in tail position, whose own tail calls end the function
/// (`lang.md` 2.14, 5).
fn tail_terms(store: &lus_core::store::TermStore, body: TermId) -> BTreeSet<TermId> {
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![body];
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        match store.term(term) {
            Some(Term::App(head, _)) => {
                if let Some(Term::Fix(id)) = store.term(head)
                    && let Some(data) = store.fix_data(id)
                    && data.kind == FixKind::Loop
                {
                    todo.push(data.body);
                }
                out.insert(term);
            }
            Some(Term::Let(id)) => {
                if let Some(data) = store.let_data(id) {
                    todo.push(data.body);
                }
            }
            Some(Term::Match(id)) => {
                if let Some(data) = store.match_data(id) {
                    todo.extend(
                        store
                            .branches(data.branches)
                            .iter()
                            .map(|branch| branch.body),
                    );
                    todo.extend(data.default);
                }
            }
            _ => {
                out.insert(term);
            }
        }
    }
    out
}

impl<'k, 'a> Walk<'k, 'a> {
    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    // ---- what a type cites --------------------------------------------------

    /// The cells the type `ty` cites, in `scope`, for a value in the cell
    /// `cell` when it is known. A refusal found in the type is placed at
    /// `at`.
    fn cites_of_type(
        &mut self,
        scope: &Scope,
        ty: &Value,
        cell: Option<&PlaceValue>,
        at: Origin,
    ) -> Result<Vec<Cite>, Refusal> {
        let mut collector = Collector::new(scope);
        let mut budget = 100_000;
        let ty = whnf(self.kernel, ty)?;
        collector
            .value(self.kernel, &ty, cell, &mut budget)
            .map_err(|refusal| placed(refusal, at))?;
        Ok(collector.out)
    }

    /// The cells the value of `term` cites: the cell of a lend, what the type
    /// of a variable cites, and for any other term what its type cites.
    fn cites_of_term(&mut self, scope: &Scope, term: TermId) -> Result<Vec<Cite>, Refusal> {
        let store = self.kernel.store;
        match store.term(term) {
            Some(
                Term::U64(_)
                | Term::Integer(..)
                | Term::Nat(_)
                | Term::Str(_)
                | Term::Global(_)
                | Term::Ctor(_),
            ) => Ok(Vec::new()),
            // An address and a token cite no cell: an address gives no
            // right, and a token is counted (`lang.md` 2.10).
            Some(Term::Form(_)) => Ok(Vec::new()),
            Some(Term::Var(ix)) => {
                let at = self.origin(term);
                let Some(lvl) = scope.level(ix) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                Ok(scope.cites_of(lvl).to_vec())
            }
            // A tuple type is dependent, so what a tuple lends is read off
            // its fields.
            Some(Term::Tuple(_, fields)) => {
                let mut out = Vec::new();
                for &field in store.terms(fields).to_vec().iter() {
                    out.extend(self.cites_of_term(scope, field)?);
                }
                Ok(out)
            }
            Some(Term::Lend(kind, cell)) => {
                let at = self.origin(term);
                let place = eval_place(self.kernel, scope.cx.env(), cell, at)?;
                let mut collector = Collector::new(scope);
                let mut budget = 100_000;
                collector.cell(self.kernel, &place, kind == LendKind::Mut, &mut budget)?;
                Ok(collector.out)
            }
            _ => {
                let ty = type_of(self.kernel, &scope.cx, term)?;
                let at = self.origin(term);
                self.cites_of_type(scope, &ty, None, at)
            }
        }
    }

    // ---- overlap ---------------------------------------------------------------

    /// True when the two cells overlap for an access of this kind: one is a
    /// prefix of the other, with two indices that are not decided apart
    /// counting as one. A cell behind a pointer is another cell than the
    /// pointer, so a prefix that is left through a pointer does not overlap:
    /// a move of a pointer never moves what it points to (`lang.md` 4.6, "A
    /// lend into the same value").
    fn overlap(
        &mut self,
        scope: &Scope,
        one: &PlaceValue,
        other: &PlaceValue,
    ) -> Result<bool, Refusal> {
        let one = self.rooted(scope, &scope.resolve(one))?;
        let other = self.rooted(scope, &scope.resolve(other))?;
        let (root_one, steps_one) = flatten(&one);
        let (root_other, steps_other) = flatten(&other);
        let same_root = match (&root_one, &root_other) {
            (Root::Local(a), Root::Local(b)) => a == b,
            (Root::Named(a), Root::Named(b)) => same_index(a, b),
            _ => false,
        };
        if !same_root {
            return Ok(false);
        }
        let common = steps_one.len().min(steps_other.len());
        for (first, second) in steps_one.iter().zip(&steps_other) {
            match (first, second) {
                (Step::Proj(a), Step::Proj(b)) => {
                    if a != b {
                        return Ok(false);
                    }
                }
                (Step::Val, Step::Val) => {}
                (Step::Index(a), Step::Index(b)) => {
                    if !same_index(a, b) && self.apart(scope, a, b)? {
                        return Ok(false);
                    }
                }
                _ => return Ok(true),
            }
        }
        let rest = if steps_one.len() > common {
            steps_one.get(common..)
        } else {
            steps_other.get(common..)
        };
        Ok(rest.is_none_or(|rest| rest.iter().all(|step| !matches!(step, Step::Val))))
    }

    /// The place with each cell behind a `Ptr` whose type names its
    /// allocation read as that allocation, whatever path reaches the
    /// pointer, so that a lend of the allocation and a path through the
    /// pointer name one cell (`lang.md` 2.10, 4.6).
    fn rooted(&mut self, scope: &Scope, place: &PlaceValue) -> Result<PlaceValue, Refusal> {
        enter(self.kernel, Origin::CHECKER)?;
        let done = self.rooted_step(scope, place);
        leave(self.kernel);
        done
    }

    fn rooted_step(&mut self, scope: &Scope, place: &PlaceValue) -> Result<PlaceValue, Refusal> {
        Ok(match place {
            PlaceValue::Val(inner) => {
                // A path whose types cannot be followed names the cell by
                // the path, as a pointer that names no allocation does.
                if let Ok(Some(allocation)) =
                    cells::allocation_at(self.kernel, &scope.cx, inner, Origin::CHECKER)
                {
                    return Ok(allocation);
                }
                PlaceValue::Val(Rc::new(self.rooted(scope, inner)?))
            }
            PlaceValue::Proj(inner, field) => {
                PlaceValue::Proj(Rc::new(self.rooted(scope, inner)?), *field)
            }
            PlaceValue::Index(inner, index) => {
                PlaceValue::Index(Rc::new(self.rooted(scope, inner)?), index.clone())
            }
            other => other.clone(),
        })
    }

    /// True when two indices of an array place, each a `u64`, are decided
    /// apart through `nat` of each (`lang.md` 2.10, 3.1).
    fn apart(&mut self, scope: &Scope, one: &Value, other: &Value) -> Result<bool, Refusal> {
        cells::words_apart(self.kernel, &scope.cx, one, other)
    }

    /// True when the cite conflicts with the access: it overlaps the cell,
    /// and a read conflicts with a writer only.
    fn conflicts(&mut self, scope: &Scope, cite: &Cite, access: &Access) -> Result<bool, Refusal> {
        if access.kind == Kind::Read && !cite.writer {
            return Ok(false);
        }
        self.overlap(scope, &cite.place, &access.place)
    }

    /// Refuses the access when a value alive at it cites the cell: a variable
    /// that a later term mentions, or a value in flight in the call around it.
    fn access(&mut self, scope: &Scope, live: &Live, access: &Access) -> Result<(), Refusal> {
        for cite in &live.held {
            if self.conflicts(scope, cite, access)? {
                return Err(self.refuse(access.at, Why::LendAlias));
            }
        }
        for cite in &live.into {
            if access.kind != Kind::Free && self.conflicts(scope, cite, access)? {
                return Err(self.refuse(access.at, Why::LendAlias));
            }
        }
        for &lvl in &live.vars {
            if lvl >= scope.depth() {
                continue;
            }
            let own = access.via.contains(&lvl);
            for cite in scope.cites_of(lvl).iter() {
                // A writer owns its cell for a while, so what goes through it
                // is its own; a reader is not a writer (`lang.md` 4.6, "The
                // body").
                if own && cite.writer {
                    continue;
                }
                if self.conflicts(scope, cite, access)? {
                    let why = match access.kind {
                        Kind::Read => Why::LendRead,
                        Kind::Write => Why::LendWrite,
                        Kind::Move => Why::LendMove,
                        Kind::Free => Why::LendFree,
                    };
                    return Err(self.refuse(access.at, why));
                }
            }
        }
        Ok(())
    }

    /// The access to a cell, checked when the walk checks and left out when it
    /// only collects mentions.
    fn touch(
        &mut self,
        scope: &Scope,
        live: &Live,
        check: bool,
        access: Access,
    ) -> Result<(), Refusal> {
        if check {
            self.access(scope, live, &access)?;
        }
        Ok(())
    }

    /// Refuses a write, a lend to write, or a move out whose place goes
    /// through the cell of a reader: a `Val` of a place whose content is a
    /// `Ref` (`lang.md` 4.6, "The body").
    fn not_through_reader(
        &mut self,
        scope: &Scope,
        cell: PlaceId,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let mut current = cell;
        loop {
            match store.place(current) {
                Some(Place::Val(inner)) => {
                    if let cells::Held::Cell(ty) =
                        cells::check_place(self.kernel, &scope.cx, inner, at)?
                        && matches!(whnf(self.kernel, &ty)?.kind(), ValueKind::Ref(..))
                    {
                        return Err(self.refuse(at, Why::LendReader));
                    }
                    current = inner;
                }
                Some(Place::Proj(inner, ..) | Place::Index(inner, _)) => current = inner,
                _ => return Ok(()),
            }
        }
    }

    /// The lend variables a value bound to a local is lent on from: for a
    /// lend whose place goes through the content of a lend held in a local,
    /// or for that lend itself given whole, the local and what it was lent on
    /// from in turn (`lang.md` 4.6, "Passing a lend on").
    fn lent_on_from(
        &mut self,
        scope: &Scope,
        value: TermId,
        at: Origin,
    ) -> Result<Vec<Lvl>, Refusal> {
        let store = self.kernel.store;
        match store.term(value) {
            Some(Term::Lend(_, cell)) => self.lent_through(scope, cell, at),
            Some(Term::Var(ix)) => {
                let Some(lvl) = scope.level(ix) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let Some(local) = scope.cx.at_level(lvl) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = local.ty.clone();
                if matches!(
                    whnf(self.kernel, &ty)?.kind(),
                    ValueKind::Ref(..) | ValueKind::Mut(..)
                ) {
                    Ok(scope.through(Some(lvl)))
                } else {
                    Ok(Vec::new())
                }
            }
            _ => Ok(Vec::new()),
        }
    }

    /// The lend variables a lend of `cell` goes through: the local that holds
    /// the first lend followed from the root of the place, and what that one
    /// was lent on from in turn.
    fn lent_through(
        &mut self,
        scope: &Scope,
        cell: PlaceId,
        at: Origin,
    ) -> Result<Vec<Lvl>, Refusal> {
        let store = self.kernel.store;
        let mut current = cell;
        let mut first = None;
        loop {
            match store.place(current) {
                Some(Place::Val(inner)) => {
                    first = Some(inner);
                    current = inner;
                }
                Some(Place::Proj(inner, ..) | Place::Index(inner, _)) => current = inner,
                _ => break,
            }
        }
        let Some(inner) = first else {
            return Ok(Vec::new());
        };
        let cells::Held::Cell(ty) = cells::check_place(self.kernel, &scope.cx, inner, at)? else {
            return Ok(Vec::new());
        };
        if !matches!(
            whnf(self.kernel, &ty)?.kind(),
            ValueKind::Ref(..) | ValueKind::Mut(..)
        ) {
            return Ok(Vec::new());
        }
        Ok(scope.through(self.head(scope, inner)))
    }

    /// Counts a use of the writer `lvl` whole: stored, returned or passed
    /// on, it is used at most once on a path (`lang.md` 4.6).
    fn whole_use(&mut self, lvl: Lvl, at: Origin) -> Result<(), Refusal> {
        let count = self.wholes.entry(lvl).or_insert(0);
        *count = count.saturating_add(1);
        if *count > 1 {
            return Err(self.refuse(at, Why::LendUnique));
        }
        Ok(())
    }

    /// Forgets the uses of the locals from `lvl` on, which leave the scope.
    fn forget(&mut self, lvl: Lvl) {
        self.wholes.retain(|known, _| *known < lvl);
    }

    // ---- places --------------------------------------------------------------

    /// The variable that heads a place: the cell of a local, or a cell
    /// reached from one, before a lend is followed.
    fn head(&self, scope: &Scope, cell: PlaceId) -> Option<Lvl> {
        match self.kernel.store.place(cell)? {
            Place::Cell(ix) => scope.level(ix),
            Place::Val(inner) | Place::Proj(inner, ..) | Place::Index(inner, _) => {
                self.head(scope, inner)
            }
            Place::Abstract(_) | Place::Term(_) | Place::Static => None,
        }
    }

    /// What `term` is as a path: a variable under projections, a global, or
    /// something else.
    fn path(&self, scope: &Scope, term: TermId, at: Origin) -> Result<Path, Refusal> {
        let store = self.kernel.store;
        let mut fields = Vec::new();
        let mut current = term;
        loop {
            match store.term(current) {
                Some(Term::Proj(base, field, _)) => {
                    fields.push(field);
                    current = base;
                }
                Some(Term::Var(ix)) => {
                    let Some(lvl) = scope.level(ix) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    fields.reverse();
                    return Ok(Path::Var(lvl, fields));
                }
                Some(Term::Global(_)) => return Ok(Path::Global),
                _ => return Ok(Path::Other),
            }
        }
    }

    /// The class a value of type `ty` is used at, in `scope`. A function is
    /// copied and never lent, so it has no access to make.
    fn class_of(&mut self, scope: &Scope, ty: &Value) -> Result<Class, Refusal> {
        let normal = whnf(self.kernel, ty)?;
        if matches!(normal.kind(), ValueKind::Pi(..)) {
            return Ok(Class::Zero);
        }
        Ok(class::class_of(self.kernel, &scope.cx, ty)?.counted())
    }

    /// The class the variable `lvl`, or a field of it, is used at: what is
    /// written on the binder counts for the variable whole, and the type of
    /// a field decides that field (`lang.md` 1.2).
    fn used_class(
        &mut self,
        scope: &Scope,
        (lvl, fields): (Lvl, &[u32]),
        ty: &Value,
    ) -> Result<Class, Refusal> {
        let written = match scope.written.get(lvl.0 as usize) {
            Some(written) if fields.is_empty() => *written,
            _ => Written::None,
        };
        let normal = whnf(self.kernel, ty)?;
        if matches!(normal.kind(), ValueKind::Pi(..)) {
            return Ok(Class::Zero);
        }
        class::counting(self.kernel, &scope.cx, written, ty)
    }

    /// The accesses of using the variable `lvl` under `fields`, whole or in
    /// part, as its type says: a read for a copyable value and a move for an
    /// owned one. Moving a value hands over the allocation behind every
    /// pointer it holds, which the callee may free. A `match` that takes the
    /// value apart hands them to the fields it binds instead (`frees` off).
    #[allow(clippy::too_many_arguments)]
    fn use_path(
        &mut self,
        scope: &Scope,
        live: &Live,
        check: bool,
        (lvl, fields): (Lvl, &[u32]),
        ty: &Value,
        frees: bool,
        at: Origin,
    ) -> Result<(), Refusal> {
        let class = self.used_class(scope, (lvl, fields), ty)?;
        if class == Class::Zero {
            return Ok(());
        }
        let mut place = PlaceValue::Cell(lvl);
        for &field in fields {
            place = PlaceValue::Proj(Rc::new(place), field);
        }
        let kind = if class == Class::One {
            Kind::Move
        } else {
            Kind::Read
        };
        self.touch(
            scope,
            live,
            check,
            Access {
                place: place.clone(),
                kind,
                via: scope.through(Some(lvl)),
                at,
            },
        )?;
        if kind == Kind::Move && frees {
            self.free_behind(scope, live, check, place, ty, Some(lvl), at)?;
        }
        self.use_lend(scope, live, check, lvl, ty, at)
    }

    /// A lend used whole, passed on bare or bound again, reads the cells its
    /// type cites, and writes those it cites as a writer: the callee or the
    /// value built with it uses them for as long as it runs or lives
    /// (`lang.md` 4.6, "Passing a lend on"). What goes through the lend is
    /// its own.
    fn use_lend(
        &mut self,
        scope: &Scope,
        live: &Live,
        check: bool,
        lvl: Lvl,
        ty: &Value,
        at: Origin,
    ) -> Result<(), Refusal> {
        if !check
            || !matches!(
                whnf(self.kernel, ty)?.kind(),
                ValueKind::Ref(..) | ValueKind::Mut(..)
            )
        {
            return Ok(());
        }
        for cite in self.cites_of_type(scope, ty, None, at)? {
            let kind = if cite.writer { Kind::Write } else { Kind::Read };
            self.access(
                scope,
                live,
                &Access {
                    place: cite.place,
                    kind,
                    via: scope.through(Some(lvl)),
                    at,
                },
            )?;
        }
        Ok(())
    }

    /// The frees of moving the value of type `ty` in `place`: the cell behind
    /// each pointer among its runtime fields, at any depth.
    #[allow(clippy::too_many_arguments)]
    fn free_behind(
        &mut self,
        scope: &Scope,
        live: &Live,
        check: bool,
        place: PlaceValue,
        ty: &Value,
        via: Option<Lvl>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let via = scope.through(via);
        if !check {
            return Ok(());
        }
        let mut freed = Vec::new();
        self.freed(scope, place, ty, &mut Vec::new(), &mut freed, at)?;
        for behind in freed {
            // A move gives the allocation away, to be freed or stored, and
            // the cell of a `Mut` parameter stays the caller's.
            for caller in self.callers.clone() {
                if self.overlap(scope, &caller, &behind)? {
                    return Err(self.refuse(at, Why::LendCaller));
                }
            }
            self.access(
                scope,
                live,
                &Access {
                    place: behind,
                    kind: Kind::Free,
                    via: via.clone(),
                    at,
                },
            )?;
        }
        Ok(())
    }

    /// The cells behind the pointers a value of type `ty` in `place` holds:
    /// the cell a pointer points to and those behind the pointers it holds,
    /// those of the fields of a record, of every constructor of a type, and
    /// of any element of an array. A type
    /// that holds itself by value has no size and so no cell to name a field
    /// of (`lang.md` 3.3), so it is not opened twice at the same arguments on
    /// one path.
    fn freed(
        &mut self,
        scope: &Scope,
        place: PlaceValue,
        ty: &Value,
        path: &mut Vec<(TypeConId, Vec<Value>)>,
        out: &mut Vec<PlaceValue>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let normal = whnf(self.kernel, ty)?;
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        match normal.kind() {
            // The allocation goes with the pointer, and so does every one a
            // pointer in it points to.
            ValueKind::Global(id, spine) if Some(*id) == signature.builtins().ptr => {
                let behind = PlaceValue::Val(Rc::new(place));
                out.push(behind.clone());
                if let [Elim::App(args)] = spine.as_slice() {
                    // A pointer that names its allocation gives that
                    // allocation away too, under the name a lend of it has.
                    if let Some(allocation) = args.get(ALLOCATION) {
                        let allocation = whnf(self.kernel, allocation)?;
                        out.push(match allocation.kind() {
                            ValueKind::Place(named) => scope.cx.env().resolve(named),
                            _ => PlaceValue::Abstract(allocation.clone()),
                        });
                    }
                    if let Some(held) = args.first() {
                        self.freed(scope, behind, held, path, out, at)?;
                    }
                }
            }
            ValueKind::Array(elem, _) => {
                // A variable no local names is decided apart from no index, so
                // the element it stands for is any of them.
                let any = Value::var(Lvl(scope.depth().0.saturating_add(1 << 22)));
                let element = PlaceValue::Index(Rc::new(place), any);
                self.freed(scope, element, elem, path, out, at)?;
            }
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(self.kernel, telescope, at)?;
                let mut earlier = Vec::with_capacity(list.len());
                for (binder, number) in list.iter().zip(0u32..) {
                    let field_ty = binder_type(self.kernel, telescope, binder, &earlier)?;
                    let cell = PlaceValue::Proj(Rc::new(place.clone()), number);
                    earlier.push(in_memory(&cell));
                    if binder.written != Written::Ghost {
                        self.freed(scope, cell, &field_ty, path, out, at)?;
                    }
                }
            }
            ValueKind::TypeCon(id, args) => {
                // At other arguments the type former is another type, whose
                // fields may hold other pointers.
                if met_again(self.kernel, scope.depth(), path, *id, args)? {
                    return Ok(());
                }
                // Past a few openings at ever new arguments, every allocation
                // the arguments may name is given away, as for a stuck type.
                if path.iter().filter(|(other, _)| other == id).count() >= NEW_ARGUMENTS {
                    let mut collector = Collector::new(scope);
                    collector.freeing = true;
                    let mut budget = 100_000;
                    for arg in args {
                        collector
                            .stuck(self.kernel, arg, &mut budget)
                            .map_err(|refusal| placed(refusal, at))?;
                    }
                    out.extend(collector.out.into_iter().map(|cite| cite.place));
                    return Ok(());
                }
                let Some(decl) = signature.type_con(*id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let count = store.telescope_len(decl.params) as usize;
                let params: Vec<Value> = args.iter().take(count).cloned().collect();
                path.push((*id, args.to_vec()));
                for &ctor in &decl.ctors {
                    let Some(fields) = signature.ctor(ctor).and_then(|c| store.telescope(c.fields))
                    else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let mut values = params.clone();
                    for (binder, number) in fields.iter().zip(0u32..) {
                        let field_ty = eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
                        let cell = PlaceValue::Proj(Rc::new(place.clone()), number);
                        values.push(in_memory(&cell));
                        if binder.written != Written::Ghost {
                            self.freed(scope, cell, &field_ty, path, out, at)?;
                        }
                    }
                }
                path.pop();
            }
            // A type stuck on a variable is read as it stands: a move of a
            // value of it gives away every allocation it may name.
            _ if is_stuck(&normal) => {
                let mut collector = Collector::new(scope);
                collector.freeing = true;
                let mut budget = 100_000;
                collector
                    .stuck(self.kernel, ty, &mut budget)
                    .map_err(|refusal| placed(refusal, at))?;
                out.extend(collector.out.into_iter().map(|cite| cite.place));
            }
            _ => {}
        }
        Ok(())
    }

    // ---- the walk --------------------------------------------------------------

    /// Walks `term` with `after` alive after it: the variables a later term
    /// of the path mentions and the values in flight. It gives `after` and
    /// what `term` mentions at runtime, so a caller reads what its own
    /// earlier terms find alive. `tail` is the level from which a local dies
    /// at the end of the block whose value `term` is; a lend of such a local
    /// in that value is refused. With `check` off the walk only collects
    /// mentions.
    fn go(
        &mut self,
        scope: &Scope,
        term: TermId,
        after: &Live,
        tail: Lvl,
        check: bool,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let done = self.go_term(scope, term, after, tail, check, at);
        leave(self.kernel);
        done
    }

    fn go_term(
        &mut self,
        scope: &Scope,
        term: TermId,
        after: &Live,
        tail: Lvl,
        check: bool,
        at: Origin,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let store = self.kernel.store;
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut out = after.vars.clone();
        match node {
            // A built-in form of memory lends no cell: its tokens are counted
            // by the count of uses. Its parts are walked for what they
            // mention.
            Term::Form(id) => {
                let Some(form) = store.form(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                for part in store.form_code_parts(form) {
                    out.extend(self.go(scope, part, after, scope.depth(), check)?);
                }
            }
            // The parts of a tail that is a block are walked under their own
            // scopes, and the value a block gives is looked at where its last
            // term stands.
            Term::Let(id) => return self.go_let(scope, id, after, tail, check, at, None),
            Term::Match(id) => return self.go_match(scope, id, after, tail, check, at),
            // A type, a place, the content of a cell, a constant and a
            // proof are erased or hold no cell (`lang.md` 1.3, 2.15).
            Term::Array(..)
            | Term::Ref(..)
            | Term::Mut(..)
            | Term::Place(_)
            | Term::Val(_)
            | Term::Const(..)
            | Term::Meta(_)
            | Term::TypeCon(_)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Decided(_)
            | Term::Ctor(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Global(_) => return Ok(out),
            Term::Var(ix) => {
                let Some(lvl) = scope.level(ix) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let Some(local) = scope.cx.at_level(lvl) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = local.ty.clone();
                if self.used_class(scope, (lvl, &[]), &ty)? != Class::Zero {
                    out.insert(lvl);
                    if check && matches!(whnf(self.kernel, &ty)?.kind(), ValueKind::Mut(..)) {
                        self.whole_use(lvl, at)?;
                    }
                }
                self.use_path(scope, after, check, (lvl, &[]), &ty, true, at)?;
            }
            Term::Proj(..) => match self.path(scope, term, at)? {
                Path::Var(lvl, fields) => {
                    let ty = type_of(self.kernel, &scope.cx, term)?;
                    if self.used_class(scope, (lvl, &fields), &ty)? != Class::Zero {
                        out.insert(lvl);
                    }
                    self.use_path(scope, after, check, (lvl, &fields), &ty, true, at)?;
                }
                Path::Global => {}
                Path::Other => {
                    if let Some(Term::Proj(base, ..)) = store.term(term) {
                        out.extend(self.go(scope, base, after, scope.depth(), check)?);
                    }
                }
            },
            Term::Read(cell) => {
                let place = eval_place(self.kernel, scope.cx.env(), cell, at)?;
                let ty = type_of(self.kernel, &scope.cx, term)?;
                let class = self.class_of(scope, &ty)?;
                let head = self.head(scope, cell);
                if class != Class::Zero {
                    out.extend(head);
                    let kind = if class == Class::One {
                        Kind::Move
                    } else {
                        Kind::Read
                    };
                    if check && kind == Kind::Move {
                        self.not_through_reader(scope, cell, at)?;
                    }
                    // The value read stands in no cell once it is out, so a
                    // field of it that lends an earlier field held inline would
                    // point at the cell it came from: a record that lends into
                    // itself is built in place in the heap and never moved
                    // (`lang.md` 4.6, "A lend into the same value").
                    if check {
                        self.cites_of_type(scope, &ty, None, at)?;
                    }
                    self.touch(
                        scope,
                        after,
                        check,
                        Access {
                            place: place.clone(),
                            kind,
                            via: scope.through(head),
                            at,
                        },
                    )?;
                    // An owned value read out of memory is moved out of it,
                    // with the allocations behind its pointers.
                    if kind == Kind::Move {
                        self.free_behind(scope, after, check, place, &ty, head, at)?;
                    }
                }
            }
            Term::Write(cell, value) => {
                let head = self.head(scope, cell);
                let place = eval_place(self.kernel, scope.cx.env(), cell, at)?;
                // The write comes after its value is made.
                let mut before = after.clone();
                before.vars.extend(head);
                out.extend(head);
                out.extend(self.go(scope, value, &before, scope.depth(), check)?);
                if check {
                    self.not_through_reader(scope, cell, at)?;
                    self.stored(scope, &place, value, at)?;
                }
                self.touch(
                    scope,
                    after,
                    check,
                    Access {
                        place,
                        kind: Kind::Write,
                        via: scope.through(head),
                        at,
                    },
                )?;
            }
            Term::Lend(kind, cell) => {
                let head = self.head(scope, cell);
                let place = eval_place(self.kernel, scope.cx.env(), cell, at)?;
                out.extend(head);
                if check && kind == LendKind::Mut {
                    self.not_through_reader(scope, cell, at)?;
                }
                // A reader reads the cell and a writer takes it to write.
                let kind = if kind == LendKind::Mut {
                    Kind::Write
                } else {
                    Kind::Read
                };
                self.touch(
                    scope,
                    after,
                    check,
                    Access {
                        place,
                        kind,
                        via: scope.through(head),
                        at,
                    },
                )?;
            }
            Term::Lam(telescope, body) => {
                self.function(scope, telescope, None, body, check)?;
                return Ok(out);
            }
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                match data.kind {
                    FixKind::Function => {
                        self.function(scope, data.telescope, Some(id), data.body, check)?;
                    }
                    FixKind::Loop if store.telescope_len(data.telescope) == 0 => {
                        out.extend(self.go_loop(scope, id, &[], after, check, at)?);
                    }
                    FixKind::Loop => {}
                }
                return Ok(out);
            }
            Term::List(_, items) => {
                let items = store.terms(items).to_vec();
                let classes = vec![Class::Many; items.len()];
                out.extend(self.go_args(scope, &items, &classes, after, (None, false), check)?);
            }
            Term::Repeat(_, item, _) => {
                out.extend(self.go(scope, item, after, scope.depth(), check)?);
            }
            Term::Tuple(ty, fields) => {
                let tuple_ty = eval(self.kernel, scope.cx.env(), ty)?;
                let tuple_ty = whnf(self.kernel, &tuple_ty)?;
                let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let fields = store.terms(fields).to_vec();
                let classes = self.classes(scope, telescope, &fields, at)?;
                out.extend(self.go_args(scope, &fields, &classes, after, (None, true), check)?);
            }
            Term::App(fun, args) => {
                let jump = self.jump(scope, term, fun);
                out.extend(self.go_app(scope, (fun, args), after, (check, jump), at)?);
            }
        }
        if check && scope.depth() > tail {
            self.leaves(scope, term, tail, at)?;
        }
        Ok(out)
    }

    /// Refuses the value of a block when it cites a cell of a local of the
    /// block: the local dies at the `}`, and the lend would be returned,
    /// stored in what leaves, or passed on to the next turn of a loop
    /// (`lang.md` 4.6, "Alive").
    fn leaves(
        &mut self,
        scope: &Scope,
        term: TermId,
        base: Lvl,
        at: Origin,
    ) -> Result<(), Refusal> {
        for cite in self.cites_of_term(scope, term)? {
            if local_cell(&cite.place, base) {
                return Err(self.refuse(at, Why::LendScope));
            }
        }
        Ok(())
    }

    /// Refuses a write of a value that cites a local cell dead before the
    /// cell written: the value stays there after the block of the local
    /// ends (`lang.md` 4.6, "Alive"). A local of an inner block than the one
    /// of a local cell written dies first. A cell behind a pointer, a cell a
    /// lend names and static data outlive every local.
    fn stored(
        &mut self,
        scope: &Scope,
        cell: &PlaceValue,
        value: TermId,
        at: Origin,
    ) -> Result<(), Refusal> {
        let written = match flatten(cell) {
            (Root::Local(lvl), steps) if steps.iter().all(|step| !matches!(step, Step::Val)) => {
                Some(lvl)
            }
            _ => None,
        };
        for cite in self.cites_of_term(scope, value)? {
            let (Root::Local(lent), steps) = flatten(&cite.place) else {
                continue;
            };
            if steps.iter().any(|step| matches!(step, Step::Val)) || lent >= scope.depth() {
                continue;
            }
            let dies_first = match written {
                Some(lvl) => scope.start_of(lent) > lvl,
                None => true,
            };
            if dies_first {
                return Err(self.refuse(at, Why::LendScope));
            }
        }
        Ok(())
    }

    // ---- a binding ---------------------------------------------------------------

    /// A binding and the rest of its block. A binding that follows another in
    /// the same block is given the level that block starts at as `start`; the
    /// first one starts a block.
    #[allow(clippy::too_many_arguments)]
    fn go_let(
        &mut self,
        scope: &Scope,
        id: lus_core::ids::LetId,
        after: &Live,
        tail: Lvl,
        check: bool,
        at: Origin,
        start: Option<Lvl>,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.let_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = eval(self.kernel, scope.cx.env(), data.ty)?;
        let runs = binding_scale(self.kernel, &scope.cx, data.written, &ty, data.value)?;
        let value = eval(self.kernel, scope.cx.env(), data.value)?;
        let lvl = scope.depth();
        let local = Local {
            ty: ty.clone(),
            definition: Some(value),
        };
        let cx = cells::push_binder(
            self.kernel,
            &scope.cx,
            local,
            Closedness::As(data.value, scope.depth()),
            data.twin_of,
            at,
        )?;
        // The binding cites what its declared type cites and what its value
        // does: a type that leaves the cell to the value is fixed by it.
        let mut cites = self.cites_of_type(scope, &ty, Some(&PlaceValue::Cell(lvl)), at)?;
        // Typing read the value against the declared type, where every
        // branch around it had defined what it defines (`lang.md` 2.6). So
        // the type of a value that is no variable, tuple or lend cites what
        // the declared type does, and the value is not typed again here,
        // in a context that holds none of those definitions.
        let store = self.kernel.store;
        let by_its_parts = matches!(
            store.term(data.value),
            Some(Term::Var(_) | Term::Tuple(..) | Term::Lend(..))
        );
        if runs != Class::Zero && by_its_parts {
            cites.extend(self.cites_of_term(scope, data.value)?);
        }
        let start = start.unwrap_or(lvl);
        let lent_from = self.lent_on_from(scope, data.value, at)?;
        let entry = Entry {
            cites,
            written: data.written,
            start,
            alias: None,
            lent_from,
        };
        let inner = scope.with(cx, entry);
        let mut later = match store.term(data.body) {
            Some(Term::Let(next)) => {
                let body_at = self.origin(data.body);
                enter(self.kernel, body_at)?;
                let done = self.go_let(&inner, next, after, tail, check, body_at, Some(start));
                leave(self.kernel);
                done?
            }
            _ => self.go(&inner, data.body, after, tail, check)?,
        };
        later.remove(&lvl);
        self.forget(lvl);
        if runs == Class::Zero {
            return Ok(later);
        }
        let live = Live {
            vars: later,
            held: after.held.clone(),
            into: after.into.clone(),
        };
        self.go(scope, data.value, &live, scope.depth(), check)
    }

    // ---- a match --------------------------------------------------------------------

    fn go_match(
        &mut self,
        scope: &Scope,
        id: MatchId,
        after: &Live,
        tail: Lvl,
        check: bool,
        at: Origin,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = type_of(self.kernel, &scope.cx, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        let depth = scope.depth();
        let scrutinee_at = self.origin(data.scrutinee);
        let path = self.path(scope, data.scrutinee, scrutinee_at)?;
        let cell = match &path {
            Path::Var(lvl, fields) => {
                let mut place = PlaceValue::Cell(*lvl);
                for &field in fields {
                    place = PlaceValue::Proj(Rc::new(place), field);
                }
                Some(place)
            }
            Path::Global | Path::Other => None,
        };
        let mut later = after.vars.clone();
        // A writer is used whole at most once on each path, so the uses of
        // the branches are the most of any one of them.
        let before = self.wholes.clone();
        let mut most = before.clone();
        for branch in store.branches(data.branches).to_vec() {
            self.wholes = before.clone();
            let inner = self.open_branch(scope, &ty, &branch, cell.as_ref(), at)?;
            let mentioned = self.go(&inner, branch.body, after, tail, check)?;
            later.extend(mentioned.into_iter().filter(|lvl| *lvl < depth));
            self.forget(depth);
            most_of(&mut most, &self.wholes);
        }
        if let Some(default) = data.default {
            self.wholes = before.clone();
            later.extend(self.go(scope, default, after, tail, check)?);
            most_of(&mut most, &self.wholes);
        }
        self.wholes = most;
        // Taking the scrutinee apart comes first, and uses it up when it is
        // owned (`lang.md` 2.6). What its pointers point to goes on with the
        // fields, and is freed when they are.
        let live = Live {
            vars: later.clone(),
            held: after.held.clone(),
            into: after.into.clone(),
        };
        match path {
            Path::Var(lvl, fields) => {
                if self.used_class(scope, (lvl, &fields), &ty)? != Class::Zero {
                    later.insert(lvl);
                }
                self.use_path(
                    scope,
                    &live,
                    check,
                    (lvl, &fields),
                    &ty,
                    false,
                    scrutinee_at,
                )?;
            }
            Path::Global => {}
            Path::Other => {
                later.extend(self.go(scope, data.scrutinee, &live, scope.depth(), check)?);
            }
        }
        Ok(later)
    }

    /// The scope of a branch: the fields of its constructor, or of the tuple,
    /// at the type of the scrutinee, then its hypotheses. The branch is a
    /// block of its own. When the scrutinee is the cell `cell`, each field
    /// stands for that cell's field of the same number.
    fn open_branch(
        &mut self,
        scope: &Scope,
        ty: &Value,
        branch: &BranchData,
        cell: Option<&PlaceValue>,
        at: Origin,
    ) -> Result<Scope, Refusal> {
        let start = scope.depth();
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let telescope = match (ty.kind(), branch.ctor) {
            (ValueKind::TypeCon(type_con, args), Some(ctor)) => {
                let (Some(owner), Some(decl)) =
                    (signature.type_con(*type_con), signature.ctor(ctor))
                else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let count = store.telescope_len(owner.params) as usize;
                let params: Vec<Value> = args.iter().take(count).cloned().collect();
                Telescope::of_term(Env::new().extend(&params), decl.fields)
            }
            (ValueKind::TupleTy(telescope, _), None) => telescope.clone(),
            _ => return Err(self.refuse(at, Why::Malformed)),
        };
        let list = binders(self.kernel, &telescope, at)?;
        let mut inner = scope.clone();
        let mut vars = Vec::with_capacity(list.len());
        for (binder, number) in list.iter().zip(0u32..) {
            let field = binder_type(self.kernel, &telescope, binder, &vars)?;
            vars.push(Value::var(inner.depth()));
            let alias = cell.map(|cell| PlaceValue::Proj(Rc::new(cell.clone()), number));
            inner = self.push_plain(&inner, field, start, alias)?;
        }
        let Some(hypotheses) = store.telescope(branch.hypotheses) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        for binder in hypotheses.iter().copied() {
            let held = eval(self.kernel, inner.cx.env(), binder.ty)?;
            inner = self.push_plain(&inner, held, start, None)?;
        }
        Ok(inner)
    }

    /// One more local with no value and no twin, in the block that starts at
    /// `start`.
    fn push_plain(
        &mut self,
        scope: &Scope,
        ty: Value,
        start: Lvl,
        alias: Option<PlaceValue>,
    ) -> Result<Scope, Refusal> {
        let at = PlaceValue::Cell(scope.depth());
        let cites = self.cites_of_type(scope, &ty, Some(&at), Origin::CHECKER)?;
        let cx = scope.cx.push(Local {
            ty,
            definition: None,
        });
        let entry = Entry {
            cites,
            written: Written::None,
            start,
            alias,
            lent_from: Vec::new(),
        };
        Ok(scope.with(cx, entry))
    }

    // ---- functions and loops --------------------------------------------------------------

    /// The scope under the binders of a telescope, each a local of its own
    /// type, in a block of their own. A local function or a loop calls itself
    /// by a name that stands after them.
    fn open_state(
        &mut self,
        scope: &Scope,
        telescope: lus_core::ids::TelescopeId,
        at: Origin,
    ) -> Result<Scope, Refusal> {
        let Some(list) = self.kernel.store.telescope(telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let list = list.to_vec();
        let start = scope.depth();
        let mut inner = scope.clone();
        for binder in list {
            let ty = eval(self.kernel, inner.cx.env(), binder.ty)?;
            let closedness = if binder.key {
                Closedness::Key
            } else if binder.written == Written::Ghost {
                Closedness::Closed
            } else {
                Closedness::ByType
            };
            let cell = PlaceValue::Cell(inner.depth());
            let cites = self.cites_of_type(&inner, &ty, Some(&cell), at)?;
            // A parameter that lends the cell an earlier lend parameter lends
            // is lent on from it, as a local made so is (`lang.md` 4.6,
            // "Passing a lend on").
            let lent_from = match self.kernel.store.term(binder.ty) {
                Some(Term::Ref(_, lent) | Term::Mut(_, lent)) => {
                    self.lent_through(&inner, lent, at)?
                }
                _ => Vec::new(),
            };
            let local = Local {
                ty,
                definition: None,
            };
            let cx = cells::push_binder(
                self.kernel,
                &inner.cx,
                local,
                closedness,
                binder.twin_of,
                at,
            )?;
            let entry = Entry {
                cites,
                written: binder.written,
                start,
                alias: None,
                lent_from,
            };
            inner = inner.with(cx, entry);
        }
        Ok(inner)
    }

    /// The name a `Fix` calls itself by, with the function type of its
    /// binders to its result.
    fn push_self(
        &mut self,
        scope: &Scope,
        outer: &Scope,
        id: FixId,
        at: Origin,
    ) -> Result<Scope, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let env = outer.cx.env().clone();
        let ty = Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), data.telescope),
            Closure::Term {
                env,
                term: data.result,
            },
            PiClass::Computed,
        ));
        let start = scope.start_of(outer.depth());
        let cx = scope.cx.push(Local {
            ty,
            definition: None,
        });
        let entry = Entry {
            cites: Vec::new(),
            written: Written::None,
            start,
            alias: None,
            lent_from: Vec::new(),
        };
        Ok(scope.with(cx, entry))
    }

    /// A function, or a local function that may call itself: its body is
    /// walked apart, since a function captures no lend, with what it is given
    /// as its own and nothing alive after it (`lang.md` 2.5, 4.6). A
    /// parameter held by value is a local of the frame and dies at the return,
    /// so a lend of it in the result is refused; a parameter of a lend type
    /// names the caller's cell, which is not the frame's.
    fn function(
        &mut self,
        scope: &Scope,
        telescope: lus_core::ids::TelescopeId,
        fix: Option<FixId>,
        body: TermId,
        check: bool,
    ) -> Result<(), Refusal> {
        let at = self.origin(body);
        let base = scope.depth();
        let mut inner = self.open_state(scope, telescope, at)?;
        if let Some(id) = fix {
            inner = self.push_self(&inner, scope, id, at)?;
        }
        let mut callers = Vec::new();
        for number in base.0..inner.depth().0 {
            let Some(local) = inner.cx.at_level(Lvl(number)) else {
                return Err(self.refuse(at, Why::Malformed));
            };
            let ty = local.ty.clone();
            if let ValueKind::Mut(_, place) = whnf(self.kernel, &ty)?.kind() {
                callers.push(place.clone());
            }
        }
        // The body of a function runs on a path of its own, and a function
        // captures no lend, so only its own parameters are the caller's. The
        // body of the global is the function no other term is around.
        let frame = Body {
            tails: tail_terms(self.kernel.store, body),
            base,
            global: fix.is_none() && base == Lvl(0),
            itself: fix.map(|_| Lvl(inner.depth().0.saturating_sub(1))),
        };
        let outer = std::mem::take(&mut self.wholes);
        let outer_callers = std::mem::replace(&mut self.callers, callers);
        let outer_body = std::mem::replace(&mut self.body, frame);
        let done = self.go(&inner, body, &Live::default(), base, check);
        self.wholes = outer;
        self.callers = outer_callers;
        self.body = outer_body;
        done.map(|_| ())
    }

    /// A loop run where it is written. The loop is one statement for the
    /// rule: a variable made outside it and mentioned in it is alive in the
    /// whole body, and dies after the loop (`lang.md` 4.6, "Loops and
    /// threads"). A lend of a local of a turn, the state included, is not
    /// passed on to the next one (`lang.md` 4.6, "Alive").
    fn go_loop(
        &mut self,
        scope: &Scope,
        id: FixId,
        firsts: &[TermId],
        after: &Live,
        check: bool,
        at: Origin,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let base = scope.depth();
        let opened = self.open_state(scope, data.telescope, at)?;
        let mut inner = self.push_self(&opened, scope, id, at)?;
        let itself = opened.depth();
        inner.loops.push((itself, base));
        let outside = self.go(&inner, data.body, &Live::default(), base, false)?;
        let mut alive = after.clone();
        alive
            .vars
            .extend(outside.into_iter().filter(|lvl| *lvl < base));
        if check {
            self.go(&inner, data.body, &alive, base, true)?;
            self.forget(base);
        }
        let state = Telescope::of_term(scope.cx.env().clone(), data.telescope);
        let classes = self.classes(scope, &state, firsts, at)?;
        let mut out = alive.vars.clone();
        out.extend(self.go_args(scope, firsts, &classes, &alive, (None, false), check)?);
        Ok(out)
    }

    // ---- calls -------------------------------------------------------------------------------

    /// The level the locals of the frame start at when `term`, a call of
    /// `fun`, is a tail call that reuses the frame: in tail position of the
    /// body of the function the walk stands in, of the global itself or of
    /// one of its cycle, or of the local function itself (`lang.md` 5).
    fn jump(&self, scope: &Scope, term: TermId, fun: TermId) -> Option<Lvl> {
        if !self.body.tails.contains(&term) {
            return None;
        }
        let recursive = match self.kernel.store.term(fun) {
            Some(Term::Global(id)) => {
                self.body.global && (id == self.kernel.global || self.cycle.contains(&id))
            }
            Some(Term::Var(ix)) => {
                self.body.itself.is_some() && scope.level(ix) == self.body.itself
            }
            _ => false,
        };
        recursive.then_some(self.body.base)
    }

    fn go_app(
        &mut self,
        scope: &Scope,
        (fun, args): (TermId, Range<TermId>),
        after: &Live,
        (check, jump): (bool, Option<Lvl>),
        at: Origin,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let store = self.kernel.store;
        let args = store.terms(args).to_vec();
        let mut out = after.vars.clone();
        let classes = match store.term(fun) {
            Some(Term::Fix(id)) if store.fix_data(id).map(|d| d.kind) == Some(FixKind::Loop) => {
                let fix_at = self.origin(fun);
                return self.go_loop(scope, id, &args, after, check, fix_at);
            }
            Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(out),
            Some(Term::Ctor(ctor)) => self.ctor_classes(scope, ctor, &args, at)?,
            _ => {
                let ty = type_of(self.kernel, &scope.cx, fun)?;
                let ty = whnf(self.kernel, &ty)?;
                let ValueKind::Pi(telescope, _, _) = ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                self.classes(scope, telescope, &args, at)?
            }
        };
        if classes.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        // A call of the name of an enclosing loop is the tail call that ends
        // the turn: its arguments are the state of the next one. A tail call
        // that reuses the frame passes no lend of a local of it either
        // (`lang.md` 4.6, "Alive").
        let turn = match store.term(fun) {
            Some(Term::Var(ix)) => scope
                .level(ix)
                .and_then(|lvl| scope.loops.iter().find(|(itself, _)| *itself == lvl))
                .map(|(_, base)| *base),
            _ => None,
        }
        .or(jump);
        // The head runs with the arguments made: a variable that holds a
        // function is read, a function written where it is applied is walked
        // as any function is, and a global is nothing.
        if !matches!(store.term(fun), Some(Term::Global(_) | Term::Ctor(_))) {
            let mut around = after.clone();
            for (&arg, &class) in args.iter().zip(&classes) {
                if class != Class::Zero {
                    around.vars.extend(self.go(
                        scope,
                        arg,
                        &Live::default(),
                        scope.depth(),
                        false,
                    )?);
                }
            }
            out.extend(self.go(scope, fun, &around, scope.depth(), check)?);
        }
        let build = matches!(store.term(fun), Some(Term::Ctor(_)));
        out.extend(self.go_args(scope, &args, &classes, after, (turn, build), check)?);
        Ok(out)
    }

    /// The arguments of a call, in any order: each is walked with what the
    /// others mention alive, and the lends the others make in flight
    /// (`lang.md` 2.7, 4.6). With `turn`, they are the state of the next turn
    /// of a loop whose locals start at that level; with `build`, the fields
    /// of a record being built.
    fn go_args(
        &mut self,
        scope: &Scope,
        args: &[TermId],
        classes: &[Class],
        after: &Live,
        (turn, build): (Option<Lvl>, bool),
        check: bool,
    ) -> Result<BTreeSet<Lvl>, Refusal> {
        let depth = scope.depth();
        let mut mentions: Vec<BTreeSet<Lvl>> = Vec::with_capacity(args.len());
        let mut cited: Vec<Vec<Cite>> = Vec::with_capacity(args.len());
        for (&arg, &class) in args.iter().zip(classes) {
            if class == Class::Zero {
                mentions.push(BTreeSet::new());
                cited.push(Vec::new());
                continue;
            }
            mentions.push(self.go(scope, arg, &Live::default(), depth, false)?);
            cited.push(if check {
                self.cites_of_term(scope, arg)?
            } else {
                Vec::new()
            });
        }
        let mut out = after.vars.clone();
        for (number, (&arg, &class)) in args.iter().zip(classes).enumerate() {
            if class == Class::Zero {
                continue;
            }
            let mut live = after.clone();
            for (other, (m, c)) in mentions.iter().zip(&cited).enumerate() {
                if other != number {
                    live.vars.extend(m.iter().copied());
                    if build {
                        live.into.extend(c.iter().cloned());
                    } else {
                        live.held.extend(c.iter().cloned());
                    }
                }
            }
            out.extend(self.go(scope, arg, &live, depth, check)?);
            if let (Some(base), true) = (turn, check)
                && cited
                    .get(number)
                    .is_some_and(|c| c.iter().any(|cite| local_cell(&cite.place, base)))
            {
                return Err(self.refuse(self.origin(arg), Why::LendScope));
            }
        }
        Ok(out)
    }

    /// The classes of the binders of a telescope at the arguments given for
    /// them, each binder's type with the arguments before it: what is erased
    /// at this call runs nothing and lends nothing (`lang.md` 1.3, rule 2).
    fn classes(
        &mut self,
        scope: &Scope,
        telescope: &Telescope,
        args: &[TermId],
        at: Origin,
    ) -> Result<Vec<Class>, Refusal> {
        let list = binders(self.kernel, telescope, at)?;
        if list.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut values = Vec::with_capacity(args.len());
        let mut classes = Vec::with_capacity(args.len());
        for (binder, &arg) in list.iter().zip(args) {
            let ty = binder_type(self.kernel, telescope, binder, &values)?;
            classes.push(class::counting(
                self.kernel,
                &scope.cx,
                binder.written,
                &ty,
            )?);
            values.push(eval(self.kernel, scope.cx.env(), arg)?);
        }
        Ok(classes)
    }

    /// The classes a constructor takes its arguments at: the parameters of
    /// its type erased, then its fields, each at its type under the ones
    /// before it (`lang.md` 2.4).
    fn ctor_classes(
        &mut self,
        scope: &Scope,
        ctor: lus_core::ids::CtorId,
        args: &[TermId],
        at: Origin,
    ) -> Result<Vec<Class>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let found = signature.ctor(ctor).and_then(|decl| {
            let owner = signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.params)?.len();
            let fields = store.telescope(decl.fields)?.to_vec();
            Some((params, fields))
        });
        let Some((params, fields)) = found else {
            return Err(self.refuse(at, Why::Malformed));
        };
        if args.len() != params + fields.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut classes = vec![Class::Zero; params];
        let mut values = Vec::with_capacity(args.len());
        for &arg in args.iter().take(params) {
            values.push(eval(self.kernel, scope.cx.env(), arg)?);
        }
        for (binder, &arg) in fields.iter().zip(args.iter().skip(params)) {
            let ty = eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
            classes.push(class::counting(
                self.kernel,
                &scope.cx,
                binder.written,
                &ty,
            )?);
            values.push(eval(self.kernel, scope.cx.env(), arg)?);
        }
        Ok(classes)
    }
}
