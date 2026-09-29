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

use std::collections::BTreeSet;
use std::rc::Rc;

use lus_core::ids::{Class, FixId, GlobalId, Ix, Lvl, MatchId, Origin, PlaceId, TermId};
use lus_core::term::{BranchData, FixKind, LendKind, PiClass, Place, Range, Term, Written};

use crate::eval::{binder_type, binders, enter, eval, eval_place, fresh, leave, whnf};
use crate::typing::{Closedness, Context, Local, binding_scale, type_of};
use crate::value::{Closure, Elim, Env, PlaceValue, Telescope, Value, ValueKind, same_index};
use crate::{Kernel, Refusal, Why, cells, class, conv};

/// Checks the rule of lends in the body of the global `id`. A definition that
/// is erased runs nothing and lends nothing.
pub fn check_lends(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_body(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_body(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(body) = decl.body else {
        return Ok(());
    };
    if kernel.info.erased.get(id.index() as usize) == Some(&true) || kernel.signature.is_ghost(id) {
        return Ok(());
    }
    let mut walk = Walk { kernel };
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
}

/// The locals in scope for the walk: the context typing reads, what the type
/// of each cites, and the loops the walk is inside, each by the level of its
/// name and the level its state starts at.
#[derive(Clone, Default)]
struct Scope {
    cx: Context,
    cites: Vec<Cites>,
    written: Vec<Written>,
    loops: Vec<(Lvl, Lvl)>,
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

    fn with(&self, cx: Context, cites: Vec<Cite>, written: Written) -> Scope {
        let mut list = self.cites.clone();
        list.push(Rc::new(cites));
        let mut marks = self.written.clone();
        marks.push(written);
        Scope {
            cx,
            cites: list,
            written: marks,
            loops: self.loops.clone(),
        }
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

/// Every variable of a level below `depth` that a value mentions, and every
/// cell it names as a lend. A function type cites nothing: a lambda captures
/// no lend (`lang.md` 4.6).
struct Collector<'s> {
    scope: &'s Scope,
    depth: u32,
    out: Vec<Cite>,
}

impl Collector<'_> {
    fn value(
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
            ValueKind::Ref(held, place) | ValueKind::Mut(held, place) => {
                let writer = matches!(value.kind(), ValueKind::Mut(..));
                self.cell(kernel, place, writer, budget)?;
                self.value(kernel, held, budget)?;
            }
            ValueKind::Lent(kind, place) => {
                self.cell(kernel, place, *kind == LendKind::Mut, budget)?;
            }
            ValueKind::Var(lvl, spine) => {
                self.level(*lvl);
                self.spine(kernel, spine, budget)?;
            }
            ValueKind::Global(_, spine) => self.spine(kernel, spine, budget)?,
            ValueKind::TypeCon(_, args) | ValueKind::Ctor(_, args) | ValueKind::Tuple(args) => {
                for arg in args {
                    self.value(kernel, arg, budget)?;
                }
            }
            ValueKind::Array(elem, len) => {
                self.value(kernel, elem, budget)?;
                self.value(kernel, len, budget)?;
            }
            ValueKind::TupleTy(telescope, _) => self.telescope(kernel, telescope, budget)?,
            ValueKind::Place(place) => {
                for part in place.values() {
                    self.value(kernel, &part, budget)?;
                }
            }
            ValueKind::Decided(_, spine) | ValueKind::Fix(_, _, spine) => {
                self.spine(kernel, spine, budget)?;
            }
            ValueKind::Pi(..)
            | ValueKind::Lam(..)
            | ValueKind::Sort(..)
            | ValueKind::Nat(_)
            | ValueKind::U64(_)
            | ValueKind::Str(_)
            | ValueKind::Memory(..) => {}
        }
        Ok(())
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
                    self.value(kernel, arg, budget)?;
                }
            }
        }
        Ok(())
    }

    /// A tuple type: the types of its fields, read with a variable for each
    /// binder, which are past `depth` and cite nothing.
    fn telescope(
        &mut self,
        kernel: &mut Kernel,
        telescope: &Telescope,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let vars = fresh(Lvl(self.depth.saturating_add(1 << 20)), list.len());
        for (at, binder) in list.iter().enumerate() {
            let earlier = vars.get(..at).unwrap_or(&[]);
            let ty = binder_type(kernel, telescope, binder, earlier)?;
            self.value(kernel, &ty, budget)?;
        }
        Ok(())
    }

    /// The cells the type of a variable cites, when it is in scope.
    fn level(&mut self, lvl: Lvl) {
        if lvl.0 < self.depth {
            for cite in self.scope.cites_of(lvl).iter() {
                self.out.push(cite.clone());
            }
        }
    }

    /// A lend of `place`: the cell, and what the root of the cell cites.
    fn cell(
        &mut self,
        kernel: &mut Kernel,
        place: &PlaceValue,
        writer: bool,
        budget: &mut u32,
    ) -> Result<(), Refusal> {
        self.out.push(Cite {
            place: place.clone(),
            writer,
        });
        if let (Root::Local(lvl), _) = flatten(place) {
            self.level(lvl);
        }
        for part in place.values() {
            self.value(kernel, &part, budget)?;
        }
        Ok(())
    }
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

/// One access to a cell, and the variable it goes through when it goes
/// through one: a write through a writer is the writer's own.
struct Access {
    place: PlaceValue,
    kind: Kind,
    via: Option<Lvl>,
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
}

impl<'k, 'a> Walk<'k, 'a> {
    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    // ---- what a type cites --------------------------------------------------

    /// The cells the type `ty` cites, in `scope`.
    fn cites_of_type(&mut self, scope: &Scope, ty: &Value) -> Result<Vec<Cite>, Refusal> {
        let mut collector = Collector {
            scope,
            depth: scope.depth().0,
            out: Vec::new(),
        };
        let mut budget = 100_000;
        let ty = whnf(self.kernel, ty)?;
        collector.value(self.kernel, &ty, &mut budget)?;
        Ok(collector.out)
    }

    /// The cells the value of `term` cites: the cell of a lend, what the type
    /// of a variable cites, and for any other term what its type cites.
    fn cites_of_term(&mut self, scope: &Scope, term: TermId) -> Result<Vec<Cite>, Refusal> {
        let store = self.kernel.store;
        match store.term(term) {
            Some(Term::U64(_) | Term::Nat(_) | Term::Str(_) | Term::Global(_) | Term::Ctor(_)) => {
                Ok(Vec::new())
            }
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
                let mut collector = Collector {
                    scope,
                    depth: scope.depth().0,
                    out: Vec::new(),
                };
                let mut budget = 100_000;
                collector.cell(self.kernel, &place, kind == LendKind::Mut, &mut budget)?;
                Ok(collector.out)
            }
            _ => {
                let ty = type_of(self.kernel, &scope.cx, term)?;
                self.cites_of_type(scope, &ty)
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
        let (root_one, steps_one) = flatten(one);
        let (root_other, steps_other) = flatten(other);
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

    /// True when two indices are decided apart: two closed numbers that
    /// differ, or a local in scope whose type is `Not(Eq(Nat, i, j))` either
    /// way round (`lang.md` 2.10, 3.1).
    fn apart(&mut self, scope: &Scope, one: &Value, other: &Value) -> Result<bool, Refusal> {
        let first = whnf(self.kernel, one)?;
        let second = whnf(self.kernel, other)?;
        if let (ValueKind::Nat(a), ValueKind::Nat(b)) = (first.kind(), second.kind()) {
            return Ok(a != b);
        }
        let builtins = *self.kernel.signature.builtins();
        let (Some(nat), Some(eq), Some(not)) = (builtins.nat, builtins.eq, builtins.not) else {
            return Ok(false);
        };
        let types: Vec<Value> = scope.cx.locals().map(|local| local.ty.clone()).collect();
        for (left, right) in [(one, other), (other, one)] {
            let same = Value::new(ValueKind::TypeCon(
                eq,
                vec![
                    Value::new(ValueKind::TypeCon(nat, Vec::new())),
                    left.clone(),
                    right.clone(),
                ],
            ));
            let fact = Value::new(ValueKind::Global(not, vec![Elim::App(vec![same])]));
            for ty in &types {
                if conv::conv(self.kernel, scope.depth(), ty, &fact)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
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
        for &lvl in &live.vars {
            if Some(lvl) == access.via || lvl >= scope.depth() {
                continue;
            }
            for cite in scope.cites_of(lvl).iter() {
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
    /// owned one. Moving a pointer hands over the allocation it points to,
    /// which the callee may free.
    fn use_path(
        &mut self,
        scope: &Scope,
        live: &Live,
        check: bool,
        (lvl, fields): (Lvl, &[u32]),
        ty: &Value,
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
                via: Some(lvl),
                at,
            },
        )?;
        if kind == Kind::Move && self.is_pointer(ty)? {
            let behind = PlaceValue::Val(Rc::new(place));
            self.touch(
                scope,
                live,
                check,
                Access {
                    place: behind,
                    kind: Kind::Free,
                    via: Some(lvl),
                    at,
                },
            )?;
        }
        Ok(())
    }

    fn is_pointer(&mut self, ty: &Value) -> Result<bool, Refusal> {
        let normal = whnf(self.kernel, ty)?;
        Ok(match normal.kind() {
            ValueKind::Global(id, _) => Some(*id) == self.kernel.signature.builtins().ptr,
            _ => false,
        })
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
            // The parts of a tail that is a block are walked under their own
            // scopes, and the value a block gives is looked at where its last
            // term stands.
            Term::Let(id) => return self.go_let(scope, id, after, tail, check, at),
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
                }
                self.use_path(scope, after, check, (lvl, &[]), &ty, at)?;
            }
            Term::Proj(..) => match self.path(scope, term, at)? {
                Path::Var(lvl, fields) => {
                    let ty = type_of(self.kernel, &scope.cx, term)?;
                    if self.used_class(scope, (lvl, &fields), &ty)? != Class::Zero {
                        out.insert(lvl);
                    }
                    self.use_path(scope, after, check, (lvl, &fields), &ty, at)?;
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
                    self.touch(
                        scope,
                        after,
                        check,
                        Access {
                            place,
                            kind,
                            via: head,
                            at,
                        },
                    )?;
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
                self.touch(
                    scope,
                    after,
                    check,
                    Access {
                        place,
                        kind: Kind::Write,
                        via: head,
                        at,
                    },
                )?;
            }
            Term::Lend(kind, cell) => {
                let head = self.head(scope, cell);
                let place = eval_place(self.kernel, scope.cx.env(), cell, at)?;
                out.extend(head);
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
                        via: head,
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
                out.extend(self.go_args(scope, &items, &classes, after, None, check)?);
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
                out.extend(self.go_args(scope, &fields, &classes, after, None, check)?);
            }
            Term::App(fun, args) => {
                out.extend(self.go_app(scope, fun, args, after, check, at)?);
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

    // ---- a binding ---------------------------------------------------------------

    fn go_let(
        &mut self,
        scope: &Scope,
        id: lus_core::ids::LetId,
        after: &Live,
        tail: Lvl,
        check: bool,
        at: Origin,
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
        let mut cited = self.cites_of_type(scope, &ty)?;
        if runs != Class::Zero {
            cited.extend(self.cites_of_term(scope, data.value)?);
        }
        let inner = scope.with(cx, cited, data.written);
        let mut later = self.go(&inner, data.body, after, tail, check)?;
        later.remove(&lvl);
        if runs == Class::Zero {
            return Ok(later);
        }
        let live = Live {
            vars: later,
            held: after.held.clone(),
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
        let mut later = after.vars.clone();
        for branch in store.branches(data.branches).to_vec() {
            let inner = self.open_branch(scope, &ty, &branch, at)?;
            let mentioned = self.go(&inner, branch.body, after, tail, check)?;
            later.extend(mentioned.into_iter().filter(|lvl| *lvl < depth));
        }
        if let Some(default) = data.default {
            later.extend(self.go(scope, default, after, tail, check)?);
        }
        // Taking the scrutinee apart comes first, and uses it up when it is
        // owned (`lang.md` 2.6).
        let scrutinee_at = self.origin(data.scrutinee);
        let live = Live {
            vars: later.clone(),
            held: after.held.clone(),
        };
        match self.path(scope, data.scrutinee, scrutinee_at)? {
            Path::Var(lvl, fields) => {
                if self.used_class(scope, (lvl, &fields), &ty)? != Class::Zero {
                    later.insert(lvl);
                }
                self.use_path(scope, &live, check, (lvl, &fields), &ty, scrutinee_at)?;
            }
            Path::Global => {}
            Path::Other => {
                later.extend(self.go(scope, data.scrutinee, &live, scope.depth(), check)?);
            }
        }
        Ok(later)
    }

    /// The scope of a branch: the fields of its constructor, or of the tuple,
    /// at the type of the scrutinee, then its hypotheses.
    fn open_branch(
        &mut self,
        scope: &Scope,
        ty: &Value,
        branch: &BranchData,
        at: Origin,
    ) -> Result<Scope, Refusal> {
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
        for binder in &list {
            let field = binder_type(self.kernel, &telescope, binder, &vars)?;
            vars.push(Value::var(inner.depth()));
            inner = self.push_plain(&inner, field)?;
        }
        let Some(hypotheses) = store.telescope(branch.hypotheses) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        for binder in hypotheses.iter().copied() {
            let held = eval(self.kernel, inner.cx.env(), binder.ty)?;
            inner = self.push_plain(&inner, held)?;
        }
        Ok(inner)
    }

    /// One more local with no value and no twin.
    fn push_plain(&mut self, scope: &Scope, ty: Value) -> Result<Scope, Refusal> {
        let cited = self.cites_of_type(scope, &ty)?;
        let cx = scope.cx.push(Local {
            ty,
            definition: None,
        });
        Ok(scope.with(cx, cited, Written::None))
    }

    // ---- functions and loops --------------------------------------------------------------

    /// The scope under the binders of a telescope, each a local of its own
    /// type. A local function or a loop calls itself by a name that stands
    /// after them.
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
            let cited = self.cites_of_type(&inner, &ty)?;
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
            inner = inner.with(cx, cited, binder.written);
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
        let cx = scope.cx.push(Local {
            ty,
            definition: None,
        });
        Ok(scope.with(cx, Vec::new(), Written::None))
    }

    /// A function, or a local function that may call itself: its body is
    /// walked apart, since a function captures no lend, with what it is given
    /// as its own and nothing alive after it (`lang.md` 2.5, 4.6). The
    /// parameters are the caller's or the callee's own by their types, so a
    /// lend of one that a result names is not a lend of a local.
    fn function(
        &mut self,
        scope: &Scope,
        telescope: lus_core::ids::TelescopeId,
        fix: Option<FixId>,
        body: TermId,
        check: bool,
    ) -> Result<(), Refusal> {
        let at = self.origin(body);
        let mut inner = self.open_state(scope, telescope, at)?;
        if let Some(id) = fix {
            inner = self.push_self(&inner, scope, id, at)?;
        }
        let base = inner.depth();
        self.go(&inner, body, &Live::default(), base, check)
            .map(|_| ())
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
        }
        let state = Telescope::of_term(scope.cx.env().clone(), data.telescope);
        let classes = self.classes(scope, &state, firsts, at)?;
        let mut out = alive.vars.clone();
        out.extend(self.go_args(scope, firsts, &classes, &alive, None, check)?);
        Ok(out)
    }

    // ---- calls -------------------------------------------------------------------------------

    fn go_app(
        &mut self,
        scope: &Scope,
        fun: TermId,
        args: Range<TermId>,
        after: &Live,
        check: bool,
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
        // the turn: its arguments are the state of the next one.
        let turn = match store.term(fun) {
            Some(Term::Var(ix)) => scope
                .level(ix)
                .and_then(|lvl| scope.loops.iter().find(|(itself, _)| *itself == lvl))
                .map(|(_, base)| *base),
            _ => None,
        };
        // The head runs with the arguments made: a variable that holds a
        // function is read, and a global is nothing.
        if let Some(Term::Var(_)) = store.term(fun) {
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
        out.extend(self.go_args(scope, &args, &classes, after, turn, check)?);
        Ok(out)
    }

    /// The arguments of a call, in any order: each is walked with what the
    /// others mention alive, and the lends the others make in flight
    /// (`lang.md` 2.7, 4.6). With `turn`, they are the state of the next turn
    /// of a loop whose locals start at that level.
    fn go_args(
        &mut self,
        scope: &Scope,
        args: &[TermId],
        classes: &[Class],
        after: &Live,
        turn: Option<Lvl>,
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
                    live.held.extend(c.iter().cloned());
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
