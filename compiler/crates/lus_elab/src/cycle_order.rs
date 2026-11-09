//! The order of measures of a cycle of forward declarations that no
//! parameter proves (`lang.md` 2.14): one measure of each member at each
//! place of the order, found from a table of what each call does to each
//! pair of measures, as Lean's `GuessLex` finds one for mutual recursion
//! (Bulwahn, Krauss and Nipkow, TPHOLs 2007).
//!
//! A column gives each member one of its candidates. It fits the calls left
//! when at each of them the callee's candidate at the arguments is below the
//! caller's at the parameters, or the two are one value, and it is below at
//! one at least. The calls it is below at are dropped, and the next column is
//! looked for, until none is left. A column that fits never keeps an order
//! from being found, so the first one found is taken.

use std::collections::{BTreeMap, BTreeSet};

use lus_term::ids::{GlobalId, Lvl, TermId};

use crate::items::ItemRef;

/// What the runs of the elaborator learn of the cycles of forward
/// declarations that no parameter proves. A first run finds such a cycle; the
/// next elaborates each member with the table of its calls filled; the last
/// gives each member a fuel over the order found.
#[derive(Clone, Default, Debug)]
pub struct Cycles {
    /// Each such cycle, by the items of its members.
    pub cycles: Vec<Vec<ItemRef>>,
    /// The table each member filled: its candidates, and what each call it
    /// makes of the cycle does to them.
    pub tables: BTreeMap<ItemRef, Table>,
    /// The order of each member: the places of its candidates, as long as
    /// those of every other member of its cycle.
    pub orders: BTreeMap<ItemRef, Vec<u32>>,
    /// The cycles, by their place, for which no order was found.
    pub failed: BTreeSet<usize>,
    /// The cycles the last run found that were not known before.
    pub found: Vec<Vec<ItemRef>>,
    /// The function with a fuel each member of an ordered cycle calls, by
    /// the member's global, in the run being made.
    pub fuelled: BTreeMap<GlobalId, GlobalId>,
    /// The same, by the member's item, from where it is declared.
    pub functions: BTreeMap<ItemRef, GlobalId>,
    /// Whether the orders came from the cache, unchecked by any run yet.
    pub hinted: bool,
    /// Whether a hint of the cache was refuted, so no other is asked.
    pub no_hints: bool,
}

impl Cycles {
    /// The cycle that holds `item`, by its place, when it is known.
    pub fn cycle_of(&self, item: ItemRef) -> Option<usize> {
        self.cycles.iter().position(|cycle| cycle.contains(&item))
    }

    /// Whether the item is a member that this run elaborates to fill its
    /// table: its cycle is known and has no order yet.
    pub fn tabled(&self, item: ItemRef) -> bool {
        self.cycle_of(item)
            .is_some_and(|at| !self.failed.contains(&at))
            && !self.orders.contains_key(&item)
    }

    /// Finds the order of every known cycle whose members all filled their
    /// table and that has none yet, and says whether any cycle was settled,
    /// with an order or with none: the run after this one gives the fuel, or
    /// elaborates the members as they are written.
    pub fn solve(&mut self) -> bool {
        let mut any = false;
        for (at, cycle) in self.cycles.iter().enumerate() {
            if self.failed.contains(&at) || cycle.iter().all(|item| self.orders.contains_key(item))
            {
                continue;
            }
            let tables: Option<Vec<&Table>> =
                cycle.iter().map(|item| self.tables.get(item)).collect();
            let Some(tables) = tables else {
                self.failed.insert(at);
                any = true;
                continue;
            };
            let counts: Vec<usize> = tables.iter().map(|table| table.count).collect();
            let mut calls = Vec::new();
            for (caller, table) in tables.iter().enumerate() {
                for (callee, rel) in &table.calls {
                    if let Some(callee) = cycle.iter().position(|item| item == callee) {
                        calls.push(Call {
                            caller,
                            callee,
                            rel: rel.clone(),
                        });
                    }
                }
            }
            match find(&counts, &calls) {
                Some(order) => {
                    for (member, item) in cycle.iter().enumerate() {
                        let places = order
                            .iter()
                            .map(|column| column.get(member).copied().unwrap_or(0))
                            .map(|place| u32::try_from(place).unwrap_or(u32::MAX))
                            .collect();
                        self.orders.insert(*item, places);
                    }
                    any = true;
                }
                None => {
                    self.failed.insert(at);
                    any = true;
                }
            }
        }
        any
    }
}

/// The table one member of a cycle fills.
#[derive(Clone, Default, Debug)]
pub struct Table {
    /// How many candidates the member has.
    pub count: usize,
    /// Each call it makes of a member of its cycle, itself included: the
    /// callee, and what the call does to each pair of candidates.
    pub calls: Vec<(ItemRef, Vec<Vec<Rel>>)>,
}

/// Which run a member of a cycle is elaborated in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The run that fills its table: its measure is searched as one
    /// function's is, and each call of another member asks the decrease of
    /// each of the callee's candidates.
    Table,
    /// The run that gives it its fuel: its calls of the members call their
    /// functions with a fuel.
    Fuel,
}

/// The member of a cycle the statement being elaborated defines.
#[derive(Clone, Debug)]
pub struct Member {
    /// Its item.
    pub item: ItemRef,
    /// Which run this is.
    pub mode: Mode,
    /// Its function with a fuel, in the run that gives the fuel.
    pub function: Option<GlobalId>,
    /// The function its definition writes, which is fuelled.
    pub value: Option<lus_syntax::ast::ExprId>,
    /// Its place in the cycle, which is its last candidate.
    pub place: u32,
    /// The names of the members: a test whose side that leaves calls none
    /// of them gives a candidate.
    pub names: Vec<lus_syntax::intern::Symbol>,
    /// The members, by their globals: the item, and its candidates as
    /// closed functions of its parameters, its place last.
    pub callees: BTreeMap<GlobalId, (ItemRef, Vec<TermId>)>,
    /// The `below` of the member's own fuel, once its body opened it.
    pub below: Option<Lvl>,
    /// The search of its measure, in the run that fills its table.
    pub search: Option<u32>,
    /// The decreases the calls of other members ask, in the order the calls
    /// were met.
    pub probes: Vec<Probe>,
    /// How many calls of other members were met.
    pub calls: u32,
    /// The call being made as any call is, which the hook leaves alone.
    pub skip: Option<lus_syntax::ast::ExprId>,
}

impl Member {
    /// Forgets what an attempt at the statement found, before the next.
    pub fn start_attempt(&mut self) {
        self.below = None;
        self.search = None;
        self.probes.clear();
        self.calls = 0;
        self.skip = None;
    }
}

/// The function a member's definition writes: its expression, the function,
/// and the class of its type.
type Written = (
    lus_syntax::ast::ExprId,
    lus_syntax::ast::FunctionId,
    lus_term::term::PiClass,
);

/// The member of a known cycle a statement declares or defines, in the run
/// that fills the tables or in the one that gives the fuel (`lang.md` 2.14).
/// At the member's forward declaration, or at its definition when it has
/// none, the run that gives the fuel declares its function with a fuel. The
/// context of the member is for its definition: `declaration` says the
/// statement is the forward declaration, which has none.
///
/// # Called by
///
/// `crate::top::item_statement`.
pub(crate) fn begin_member<'r>(
    ctx: &mut crate::ctx::Ctx<'_, 'r>,
    item: ItemRef,
    declaration: bool,
) -> crate::error::Elab<'r, Option<Member>> {
    let Some(at) = ctx.cycles().cycle_of(item) else {
        return Ok(None);
    };
    if ctx.cycles().failed.contains(&at) {
        return Ok(None);
    }
    let cycle = ctx.cycles().cycles.get(at).cloned().unwrap_or_default();
    let mut members: Vec<(ItemRef, lus_syntax::intern::Symbol, Written)> = Vec::new();
    for member in &cycle {
        let Some(found) = ctx
            .session()
            .items(member.module)
            .get(member.index as usize)
            .copied()
        else {
            return Ok(None);
        };
        let Some(written) = written_function(ctx, found.definition) else {
            return Ok(None);
        };
        members.push((*member, found.name.sym, written));
    }
    let names: Vec<lus_syntax::intern::Symbol> = members.iter().map(|(_, sym, _)| *sym).collect();
    let Some(place) = members.iter().position(|(member, ..)| *member == item) else {
        return Ok(None);
    };
    let place = u32::try_from(place).unwrap_or(u32::MAX);
    let Some(&(_, own_name, own)) = members.get(place as usize) else {
        return Ok(None);
    };
    let mode = match ctx.cycles().orders.get(&item).cloned() {
        Some(order) => {
            // Its function is declared where its name is: at the forward
            // declaration, or at the definition when it has none.
            if !ctx.cycles().functions.contains_key(&item) {
                let text = format!("{}#fuel", ctx.text(own_name));
                let named = ctx.made_name(&text);
                let function = crate::measure_search::member_function(
                    ctx,
                    own,
                    (&names, place),
                    &order,
                    named,
                )?;
                ctx.cycles_mut().functions.insert(item, function);
            }
            Mode::Fuel
        }
        None => Mode::Table,
    };
    let order = ctx.cycles().orders.get(&item).cloned();
    ctx.set_statement_mode(statement_mode(mode, place, order.as_deref()));
    if declaration {
        return Ok(None);
    }
    let mut callees = BTreeMap::new();
    if mode == Mode::Table {
        for (at, (member, _, (expr, id, class))) in members.iter().enumerate() {
            let Some(global) = ctx.global_of_item(*member) else {
                continue;
            };
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            let found = crate::measure_search::of_member(ctx, *expr, *id, *class, (&names, at))?;
            callees.insert(
                global,
                (*member, found.into_iter().map(|(_, term)| term).collect()),
            );
        }
    }
    Ok(Some(Member {
        item,
        mode,
        place,
        function: ctx.cycles().functions.get(&item).copied(),
        value: Some(own.0),
        names,
        callees,
        below: None,
        search: None,
        probes: Vec::new(),
        calls: 0,
        skip: None,
    }))
}

/// Ends the statement of a member: the members after it call its function
/// with a fuel by its global, which it has now.
///
/// # Called by
///
/// `crate::top::item_statement`.
pub(crate) fn end_member(ctx: &mut crate::ctx::Ctx<'_, '_>, item: ItemRef) {
    ctx.set_member(None);
    ctx.set_statement_mode(0);
    if let Some(function) = ctx.cycles().functions.get(&item).copied()
        && let Some(global) = ctx.global_of_item(item)
    {
        ctx.cycles_mut().fuelled.insert(global, function);
    }
}

/// What a run that orders a cycle adds to the statement of one of its
/// members, as [`crate::ctx::Ctx::statement_mode`] gives it: never 0.
fn statement_mode(mode: Mode, place: u32, order: Option<&[u32]>) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::hash::DefaultHasher::new();
    (mode == Mode::Fuel, place, order).hash(&mut hasher);
    hasher.finish().max(1)
}

/// The cycles of forward declarations the items of the run read off the
/// text, each by its items in the order of the text: what a cycle the
/// structural check refuses is a part of (`lang.md` 2.2).
pub(crate) fn text_cycles(session: &crate::session::Session) -> Vec<Vec<ItemRef>> {
    let mut groups: BTreeMap<(crate::session::ModuleId, u32), Vec<ItemRef>> = BTreeMap::new();
    for module in session.modules() {
        if module.state != crate::session::ModuleState::Ok {
            continue;
        }
        for (index, item) in session.items(module.id).iter().enumerate() {
            let Some(cycle) = item.cycle else {
                continue;
            };
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            groups.entry((module.id, cycle)).or_default().push(ItemRef {
                module: module.id,
                index,
            });
        }
    }
    groups
        .into_values()
        .filter(|members| members.len() >= 2)
        .collect()
}

impl Cycles {
    /// The cycles an earlier run ordered, read from the cache for each
    /// cycle the text has: a hint, which the run that gives the fuel checks
    /// (`lang.md` 2.14). Each member the order holds is in the cycle, at the
    /// place it has in the text. Gives whether any hint was found.
    pub fn from_hints(&mut self, ctx: &mut crate::ctx::Ctx<'_, '_>) -> bool {
        let mut any = false;
        for members in text_cycles(ctx.session()) {
            let Some(orders) = crate::cache::cycle_orders(ctx, &members) else {
                continue;
            };
            let ordered: Vec<(ItemRef, Vec<u32>)> = members
                .iter()
                .zip(orders)
                .filter(|(_, order)| !order.is_empty())
                .map(|(item, order)| (*item, order))
                .collect();
            if ordered.len() < 2 {
                continue;
            }
            self.cycles
                .push(ordered.iter().map(|(item, _)| *item).collect());
            self.orders.extend(ordered);
            any = true;
        }
        self.hinted = any;
        any
    }

    /// Keeps the orders of the cycles this run gave a fuel, for each cycle
    /// the text has, in the cache: a later run starts from them.
    pub fn keep(&self, ctx: &mut crate::ctx::Ctx<'_, '_>) {
        for members in text_cycles(ctx.session()) {
            if !members.iter().any(|item| self.orders.contains_key(item)) {
                continue;
            }
            let orders: Vec<Vec<u32>> = members
                .iter()
                .map(|item| self.orders.get(item).cloned().unwrap_or_default())
                .collect();
            crate::cache::keep_cycle_orders(ctx, &members, &orders);
        }
    }
}

/// The function a definition statement writes as its whole value.
fn written_function(
    ctx: &crate::ctx::Ctx<'_, '_>,
    stmt: lus_syntax::ast::StmtId,
) -> Option<Written> {
    let lus_syntax::ast::Stmt::Def {
        value: Some(value), ..
    } = ctx.stmt(stmt)
    else {
        return None;
    };
    let (id, class) = crate::top::function_of_value(ctx, value)?;
    Some((value, id, class))
}

/// The decrease one call of another member asks of one of its candidates.
#[derive(Clone, Copy, Debug)]
pub struct Probe {
    /// The member called.
    pub callee: ItemRef,
    /// The number of the call among those of the member.
    pub call: u32,
    /// The callee's candidate.
    pub candidate: usize,
    /// The hole site of the decrease.
    pub site: usize,
}

/// A call of a member of the cycle the statement defines a member of, made
/// as any call is and then, by the run: in the run that fills the table, one
/// decrease hole for each of the callee's candidates at the arguments,
/// against the caller's measure, which the table reads and nothing else
/// does; in the run that gives the fuel, a call of the callee's function with
/// a fuel, passing `below(y, p)` (`lang.md` 2.14). `None` for any other call,
/// and for a call met before the member's fuel is open.
///
/// # Called by
///
/// `crate::call::call`.
pub(crate) fn member_call<'r>(
    ctx: &mut crate::ctx::Ctx<'_, 'r>,
    expr: lus_syntax::ast::ExprId,
    callee: lus_syntax::ast::ExprId,
    make: &mut dyn FnMut(
        &mut crate::ctx::Ctx<'_, 'r>,
    ) -> crate::error::Elab<'r, (TermId, lus_core::value::Value<'r>)>,
) -> crate::error::Elab<'r, Option<(TermId, lus_core::value::Value<'r>)>> {
    use lus_term::term::Term;
    let Some(member) = ctx.member() else {
        return Ok(None);
    };
    let (mode, below, skip) = (member.mode, member.below, member.skip);
    let Some(below) = below else {
        return Ok(None);
    };
    if skip == Some(expr) {
        return Ok(None);
    }
    let lus_syntax::ast::Expr::Name(name) = ctx.expr(callee) else {
        return Ok(None);
    };
    let crate::names::Resolved::Global(global) = crate::names::resolve(ctx, name)? else {
        return Ok(None);
    };
    let callee_item = ctx
        .member()
        .and_then(|member| member.callees.get(&global))
        .cloned();
    let fuelled = ctx.cycles().fuelled.get(&global).copied();
    match (mode, &callee_item, fuelled) {
        (Mode::Table, Some(_), _) | (Mode::Fuel, _, Some(_)) => {}
        _ => return Ok(None),
    }
    // The call itself, as any call is made.
    let skipped = ctx.member_mut().map(|member| member.skip.replace(expr));
    let made = make(ctx);
    if let (Some(member), Some(was)) = (ctx.member_mut(), skipped) {
        member.skip = was;
    }
    let (term, ty) = made?;
    let origin = ctx.origin_of_expr(expr);
    let args = match ctx.cx().store().term(term) {
        Some(Term::App(head, args)) if matches!(ctx.cx().store().term(head), Some(Term::Global(found, ..)) if found == global) => {
            ctx.cx().store().terms(args).to_vec()
        }
        _ => return Ok(Some((term, ty))),
    };
    match (callee_item, fuelled) {
        (Some((item, candidates)), _) if mode == Mode::Table => {
            let call = ctx.member().map_or(0, |member| member.calls);
            let was = ctx.set_position(crate::ctx::Position::Erased);
            let probed: crate::error::Elab<'r, Vec<Probe>> =
                (|ctx: &mut crate::ctx::Ctx<'_, 'r>| {
                    let mut probes = Vec::new();
                    for (candidate, function) in candidates.iter().enumerate() {
                        let range = ctx.cx_mut().store_mut().add_terms(&args);
                        let at = ctx.add(Term::App(*function, range), origin);
                        let y = ctx.eval(at)?;
                        let goal = crate::loops::decrease_at(ctx, below, &y)?;
                        let site = ctx.hole_sites().len();
                        ctx.hole_asked_by(&goal, origin, Some(crate::holes::AskedBy::Measure))?;
                        probes.push(Probe {
                            callee: item,
                            call,
                            candidate,
                            site,
                        });
                    }
                    Ok(probes)
                })(ctx);
            ctx.set_position(was);
            let probes = probed?;
            if let Some(member) = ctx.member_mut() {
                member.probes.extend(probes);
                member.calls = call.saturating_add(1);
            }
            Ok(Some((term, ty)))
        }
        (_, Some(function)) => {
            // The callee's function takes the same arguments and then the
            // fuel, whose type at the arguments says the callee's measure.
            let declared = crate::expr::global_type(ctx, function)?;
            let lus_core::value::Value::Pi(closure, _) = ctx.force(&declared)? else {
                return Err(crate::error::ElabError::Core(
                    lus_term::error::CoreError::Malformed,
                ));
            };
            let binders = ctx
                .cx()
                .store()
                .telescope(closure.telescope)
                .ok_or(lus_term::error::CoreError::BadId)?
                .to_vec();
            let (Some(fuel), true) = (binders.last(), binders.len() == args.len() + 1) else {
                return Ok(Some((term, ty)));
            };
            let mut values = Vec::with_capacity(args.len());
            for arg in &args {
                values.push(ctx.eval(*arg)?);
            }
            let env = closure.env.extend(ctx.cx().region(), values);
            let wanted = ctx.eval_in(&env, fuel.ty)?;
            let next = crate::loops::fuel_for(ctx, below, &wanted, origin)?;
            let mut given = args;
            given.push(next);
            let head = ctx.add_mention(lus_core::make::Head::Global(function), origin);
            let range = ctx.cx_mut().store_mut().add_terms(&given);
            Ok(Some((ctx.add(Term::App(head, range), origin), ty)))
        }
        _ => Ok(Some((term, ty))),
    }
}

/// The body of the member of a cycle the statement defines, in the run
/// that gives the fuel: its `Fix` with a fuel becomes the body of the
/// member's function with a fuel, which the other members call, with every
/// call of itself a call of that function; and `term`, the member's finished
/// body `function (params) { fix(params, first_fuel) }`, calls the function
/// in place of the `Fix` (`lang.md` 2.14). Any other body is `term` itself.
///
/// # Called by
///
/// `crate::top::define`.
pub(crate) fn lifted_body<'r>(
    ctx: &mut crate::ctx::Ctx<'_, 'r>,
    term: TermId,
) -> crate::error::Elab<'r, TermId> {
    use lus_term::error::CoreError;
    use lus_term::term::Term;
    let Some(function) = ctx
        .member()
        .filter(|member| member.mode == Mode::Fuel)
        .and_then(|member| member.function)
    else {
        return Ok(term);
    };
    let Some(Term::Lam(telescope, call)) = ctx.cx().store().term(term) else {
        return Ok(term);
    };
    let Some(Term::App(fix, args)) = ctx.cx().store().term(call) else {
        return Ok(term);
    };
    let Some(Term::Fix(id)) = ctx.cx().store().term(fix) else {
        return Ok(term);
    };
    let data = ctx.cx().store().fix_data(id).ok_or(CoreError::BadId)?;
    let origin = ctx
        .cx()
        .store()
        .origin(fix)
        .unwrap_or(lus_term::ids::Origin::CHECKER);
    let lifted = unfix(ctx, data.body, function, 0, 0)?;
    let lam = ctx.add(Term::Lam(data.telescope, lifted), origin);
    ctx.cx_mut()
        .signature_mut()
        .set_global_body(function, lam)?;
    let callee = ctx.add_mention(lus_core::make::Head::Global(function), origin);
    let called = ctx.add(Term::App(callee, args), origin);
    Ok(ctx.add(Term::Lam(telescope, called), origin))
}

/// `term`, a part of the body of a `Fix` under `inside` binders of its own
/// past the `Fix`'s name, with every call of the name a call of `function`
/// and the name gone. The `Fix` captures nothing, so no variable reaches
/// past its name.
fn unfix<'r>(
    ctx: &mut crate::ctx::Ctx<'_, 'r>,
    term: TermId,
    function: GlobalId,
    inside: u32,
    rec: u32,
) -> crate::error::Elab<'r, TermId> {
    use lus_term::error::CoreError;
    use lus_term::ids::Ix;
    use lus_term::term::Term;
    if rec >= MAX_WALK {
        return Err(crate::error::ElabError::Core(CoreError::TooDeep));
    }
    let node = ctx.cx().store().term(term).ok_or(CoreError::BadId)?;
    let origin = ctx
        .cx()
        .store()
        .origin(term)
        .unwrap_or(lus_term::ids::Origin::CHECKER);
    let made = match node {
        Term::Var(Ix(ix)) if ix < inside => return Ok(term),
        // The name of a function that calls itself stands only as a callee
        // (`lang.md` 2.8).
        Term::Var(Ix(ix)) if ix == inside => {
            return Err(crate::error::ElabError::Core(CoreError::Malformed));
        }
        Term::Var(Ix(ix)) => Term::Var(Ix(ix - 1)),
        Term::App(head, args) if matches!(ctx.cx().store().term(head), Some(Term::Var(Ix(ix))) if ix == inside) =>
        {
            let args = ctx.cx().store().terms(args).to_vec();
            let mut given = Vec::with_capacity(args.len());
            for arg in args {
                given.push(unfix(ctx, arg, function, inside, rec.saturating_add(1))?);
            }
            let callee = ctx.add_mention(lus_core::make::Head::Global(function), origin);
            let range = ctx.cx_mut().store_mut().add_terms(&given);
            Term::App(callee, range)
        }
        _ => {
            let children =
                lus_term::children::children(ctx.cx().store(), ctx.cx().signature(), node)?;
            let mut replaced = Vec::with_capacity(children.len());
            for child in children.iter() {
                replaced.push(unfix(
                    ctx,
                    child.term,
                    function,
                    inside.saturating_add(child.binders),
                    rec.saturating_add(1),
                )?);
            }
            let mut at = 0usize;
            let mut put = |_: &mut lus_core::eval::Cx<'r>, child: lus_term::children::Child| {
                let found = replaced.get(at).copied().unwrap_or(child.term);
                at += 1;
                Ok(found)
            };
            match lus_core::rebuild::map_children(ctx.cx_mut(), node, &mut put)? {
                Some(moved) => moved,
                None => return Ok(term),
            }
        }
    };
    Ok(ctx.add(made, origin))
}

/// What a call does to a pair of candidates: the callee's at the arguments
/// against the caller's at the parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    /// Below: the decrease hole holds.
    Below,
    /// One value, by conversion.
    Same,
    /// Neither, or not known.
    Other,
}

/// One call between two members of the cycle, by their places, with what it
/// does to each pair of candidates: `rel[c][d]` for the caller's candidate
/// `c` and the callee's candidate `d`.
#[derive(Clone, Debug)]
pub struct Call {
    /// The member that makes the call.
    pub caller: usize,
    /// The member it calls.
    pub callee: usize,
    /// What the call does to each pair of candidates.
    pub rel: Vec<Vec<Rel>>,
}

/// How deep the walk of a body lifted out of a `Fix` goes.
const MAX_WALK: u32 = 1 << 14;

/// How many assignments of candidates to members one column may try: past
/// it the order is not looked for further, and the cycle writes its fuel.
const TRIES: usize = 100_000;

/// The order of the cycle: for each place, the candidate of each member, by
/// their places in `counts`, the number of candidates of each member. `None`
/// when no order is found.
pub fn find(counts: &[usize], calls: &[Call]) -> Option<Vec<Vec<usize>>> {
    let mut left: Vec<usize> = (0..calls.len()).collect();
    let mut order = Vec::new();
    while !left.is_empty() {
        let column = column(counts, calls, &left)?;
        left.retain(|&at| {
            calls
                .get(at)
                .is_none_or(|call| rel_of(call, &column) != Rel::Below)
        });
        order.push(column);
    }
    Some(order)
}

/// What a call does under a column.
fn rel_of(call: &Call, column: &[usize]) -> Rel {
    let (Some(&mine), Some(&theirs)) = (column.get(call.caller), column.get(call.callee)) else {
        return Rel::Other;
    };
    call.rel
        .get(mine)
        .and_then(|row| row.get(theirs))
        .copied()
        .unwrap_or(Rel::Other)
}

/// A column that fits the calls `left`, found member by member with the
/// calls between members already given a candidate checked as soon as both
/// have one.
fn column(counts: &[usize], calls: &[Call], left: &[usize]) -> Option<Vec<usize>> {
    let mut column = vec![0; counts.len()];
    let mut tries = 0;
    assign(counts, calls, left, &mut column, 0, &mut tries).then_some(column)
}

/// Gives the members from `member` on a candidate, depth first, and says
/// whether the whole column fits.
fn assign(
    counts: &[usize],
    calls: &[Call],
    left: &[usize],
    column: &mut Vec<usize>,
    member: usize,
    tries: &mut usize,
) -> bool {
    if member == counts.len() {
        return left
            .iter()
            .filter_map(|&at| calls.get(at))
            .any(|call| rel_of(call, column) == Rel::Below);
    }
    let count = counts.get(member).copied().unwrap_or(0);
    for candidate in 0..count {
        *tries += 1;
        if *tries > TRIES {
            return false;
        }
        if let Some(slot) = column.get_mut(member) {
            *slot = candidate;
        }
        // A call between members that both have a candidate now has to keep
        // or lower its measure.
        let fits = left.iter().filter_map(|&at| calls.get(at)).all(|call| {
            call.caller > member || call.callee > member || rel_of(call, column) != Rel::Other
        });
        if fits && assign(counts, calls, left, column, member + 1, tries) {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{Call, Rel, find};

    /// `even(n)` calls `odd(n - 1)` and `odd(n)` calls `even(n - 1)`, each
    /// with one candidate, `n`.
    #[test]
    fn a_cycle_of_two_finds_one_measure_each() {
        let calls = [
            Call {
                caller: 0,
                callee: 1,
                rel: vec![vec![Rel::Below]],
            },
            Call {
                caller: 1,
                callee: 0,
                rel: vec![vec![Rel::Below]],
            },
        ];
        assert_eq!(find(&[1, 1], &calls), Some(vec![vec![0, 0]]));
    }

    /// One call keeps the first candidate of each and lowers the second;
    /// the other lowers the first. The order is the first, then the second.
    #[test]
    fn a_cycle_of_two_finds_an_order_of_two() {
        use Rel::{Below, Other, Same};
        let calls = [
            Call {
                caller: 0,
                callee: 1,
                rel: vec![vec![Same, Other], vec![Other, Below]],
            },
            Call {
                caller: 1,
                callee: 0,
                rel: vec![vec![Below, Other], vec![Other, Other]],
            },
        ];
        assert_eq!(find(&[2, 2], &calls), Some(vec![vec![0, 0], vec![1, 1]]));
    }

    #[test]
    fn a_call_that_lowers_nothing_finds_no_order() {
        let calls = [Call {
            caller: 0,
            callee: 0,
            rel: vec![vec![Rel::Same]],
        }];
        assert_eq!(find(&[1], &calls), None);
    }
}
