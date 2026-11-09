//! The rows of a `match` (`lang.md` 2.6): rows read in order, patterns
//! nested at any depth, and or-patterns, elaborated to a tree of one-level
//! core `match`es.
//!
//! **The tree.** A row is a list of patterns still to test, each on a
//! *column*: the scrutinee, or a field a split above opened. The first row
//! still possible says where to test: at the first of its patterns, in
//! reading order. The split takes that column apart with one core `match`;
//! each constructor some row names there gets a branch whose fields are new
//! columns, and the constructors no row names share the catch-all. A row
//! whose patterns are all tested is a leaf: its body. This is the order of
//! Agda's and Rocq's case trees, and of Maranget's "Compiling pattern
//! matching to good decision trees" (ML 2008) without the heuristics: the
//! column is the one the source reads first, so the tests run in the order
//! they are written.
//!
//! **Two passes.** The first plans the tree and elaborates nothing: it
//! counts the leaves each row reaches and finds a value no row takes, the
//! way Maranget's usefulness does ("Warnings for pattern matching", JFP
//! 2007). A row that reaches no leaf is LUS2003, a value no row takes is
//! LUS2014 with the value. The second builds the tree.
//!
//! **A row reached on two paths.** Its body is elaborated once, at the scope
//! of the `match`, with the names the row binds as its parameters, against
//! the type of the `match` at the scrutinee as it is. Each leaf holds a copy
//! of that term under one `Let` for each name, so every pass and the kernel
//! check ordinary code at each leaf; the backend lowers the copies as one
//! block it jumps to, as a join point (Maurer, Downen, Ariola and Peyton
//! Jones, PLDI 2017). [`Ctx::note_join`] lists the copies for it.
//!
//! A `match` takes this path only where the one-level walk of the module
//! above cannot: an or-pattern, or a row that tests inside a field followed
//! by one that takes the same constructor. Every other `match` is elaborated
//! as it was.

use super::*;

/// What a row tests: the scrutinee, or a field a split opened, by the level
/// of its local.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Column {
    /// The scrutinee of the `match`.
    Top,
    /// A field.
    Field(Lvl),
}

/// One row as a node of the tree reads it.
#[derive(Clone, Debug)]
struct Line {
    /// The row of the source, by its place among the cases.
    row: usize,
    /// The patterns still to test, in reading order. Each is a constructor,
    /// a tuple or an or-pattern: a name and `_` test nothing.
    pending: Vec<(Column, PatId)>,
    /// The names the row bound so far, each with the column it names.
    binds: Vec<(Ident, Column)>,
}

/// What a split found a column to be, for the value LUS2014 shows.
#[derive(Clone, Debug)]
enum Seen {
    /// A constructor with its fields.
    Ctor(CtorId, Vec<Lvl>),
    /// A tuple with its fields.
    Tuple(Vec<Lvl>),
}

/// What the plan knows of the path to a node: the value of each column a
/// split took apart, and what it took it apart as.
type Path<'p, 'r> = (
    &'p mut Vec<(Column, Value<'r>)>,
    &'p mut Vec<(Column, Seen)>,
);

/// What both passes read.
struct Rows<'s, 'a, 'r> {
    /// The rows of the source.
    cases: &'s [Case],
    /// The shape of the `match`, whose scrutinee is the column `Top`.
    top: &'s Shape<'a, 'r>,
    /// The depth the `Match` stands at.
    depth: Lvl,
    /// Which pattern each field of a constructor pattern takes, once read:
    /// both passes read each pattern, and its errors and spellings are
    /// given once.
    slots: Vec<(PatId, Vec<Option<PatId>>)>,
}

/// One name of a row reached on two paths, a parameter of its body.
#[derive(Clone, Copy)]
struct Param {
    /// The name.
    name: Ident,
    /// Its type, written at the depth of the `Match` and under the
    /// parameters before it.
    ty: TermId,
}

/// What the plan found.
struct Plan<'r> {
    /// How many leaves each row reaches.
    reached: Vec<u32>,
    /// The parameters of each row, read at its first leaf. Only a row that
    /// reaches two leaves needs them, so an error stays here until then.
    params: Vec<Option<Elab<'r, Vec<Param>>>>,
    /// The first value no row takes, as a pattern.
    missing: Option<String>,
}

/// A row reached on two paths: its body, once, and the copies made of it.
struct Join {
    /// The body, at the depth of the `Match` under the parameters.
    body: TermId,
    /// The parameters.
    params: Vec<Param>,
    /// The copies, the outermost `Let` of each, in the order of the tree.
    copies: Vec<TermId>,
}

/// What the build carries down the tree.
struct Build<'s, 'a, 'b, 'c, 'r> {
    rows: Rows<'s, 'a, 'r>,
    /// The body of each row reached on two paths.
    joins: Vec<Option<Join>>,
    /// What each column split on this path is: the constructor applied to
    /// its fields, which a name of the column takes (`lang.md` 2.6).
    known: Vec<(Column, Value<'r>)>,
    /// The body of the one row of a binding that has no expression.
    rest: Rest<'b, 'c, 'r>,
}

// ---- when ------------------------------------------------------------------

/// Whether a `match` needs its rows: an or-pattern, or a row that tests
/// inside a field followed by a row that takes the same constructor, or
/// takes any. Without one, each constructor has one row and the one-level
/// walk reads it.
pub(super) fn needed<'r>(ctx: &Ctx<'_, 'r>, cases: &[Case]) -> bool {
    /// What a row takes at the top.
    #[derive(PartialEq)]
    enum Head {
        Ctor(lus_syntax::intern::Symbol),
        Tuple,
        Any,
        Other,
    }
    let mut testing: Vec<Head> = Vec::new();
    for case in cases {
        if has_or(ctx, case.pat, 0) {
            return true;
        }
        let (pat, _) = without_as(ctx, case.pat);
        let (head, fields) = match ctx.pat(pat) {
            Pat::Ctor { name, fields, .. } => (Head::Ctor(name.sym), Some(fields)),
            Pat::Tuple(fields) => (Head::Tuple, Some(fields)),
            Pat::Wildcard | Pat::Name(_) => (Head::Any, None),
            _ => (Head::Other, None),
        };
        let reaches = match head {
            Head::Any => !testing.is_empty(),
            Head::Other => false,
            ref one => testing.contains(one),
        };
        if reaches {
            return true;
        }
        if let Some(fields) = fields
            && fields_test(ctx, fields)
        {
            testing.push(head);
        }
    }
    false
}

/// Whether a pattern holds an or-pattern.
fn has_or<'r>(ctx: &Ctx<'_, 'r>, pat: PatId, rec: u32) -> bool {
    if rec >= MAX_DEPTH {
        return false;
    }
    match ctx.pat(pat) {
        Pat::Or { .. } => true,
        Pat::As { pat, .. } => has_or(ctx, pat, rec.saturating_add(1)),
        Pat::Ctor { fields, .. } | Pat::Tuple(fields) => fields_of_range(ctx, fields)
            .iter()
            .any(|field| has_or(ctx, field.pat, rec.saturating_add(1))),
        Pat::Error | Pat::Wildcard | Pat::Name(_) => false,
    }
}

/// Whether a pattern on a field tests anything: it holds a constructor.
fn fields_test<'r>(ctx: &Ctx<'_, 'r>, fields: Range<FieldPat>) -> bool {
    fields_of_range(ctx, fields)
        .iter()
        .any(|field| tests(ctx, field.pat, 0))
}

/// Whether a pattern holds a constructor or an or-pattern.
fn tests<'r>(ctx: &Ctx<'_, 'r>, pat: PatId, rec: u32) -> bool {
    if rec >= MAX_DEPTH {
        return true;
    }
    match ctx.pat(pat) {
        Pat::Ctor { .. } | Pat::Or { .. } => true,
        Pat::As { pat, .. } => tests(ctx, pat, rec.saturating_add(1)),
        Pat::Tuple(fields) => fields_of_range(ctx, fields)
            .iter()
            .any(|field| tests(ctx, field.pat, rec.saturating_add(1))),
        Pat::Error | Pat::Wildcard | Pat::Name(_) => false,
    }
}

/// The field patterns of a range.
fn fields_of_range<'r>(ctx: &Ctx<'_, 'r>, fields: Range<FieldPat>) -> Vec<FieldPat> {
    ctx.ast()
        .map_or(Vec::new(), |ast| ast.field_pats(fields).to_vec())
}

// ---- the whole --------------------------------------------------------------

/// The `match` of `cases` on the scrutinee of `shape`: the plan, the bodies
/// of the rows reached on two paths, and the tree.
pub(super) fn start<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    cases: &[Case],
    at: Origin,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
    for case in cases {
        same_names(ctx, case.pat, 0)?;
    }
    let mut lines = Vec::with_capacity(cases.len());
    for (row, case) in cases.iter().enumerate() {
        let mut line = Line {
            row,
            pending: Vec::new(),
            binds: Vec::new(),
        };
        push(ctx, &mut line, Column::Top, case.pat)?;
        lines.push(line);
    }
    let mut rows = Rows {
        cases,
        top: shape,
        depth: ctx.depth(),
        slots: Vec::new(),
    };
    let ty = ctx.force(&shape.subject.ty)?;

    // 1. The plan.
    let mut plan = Plan {
        reached: vec![0; cases.len()],
        params: (0..cases.len()).map(|_| None).collect(),
        missing: None,
    };
    let mut known = Vec::new();
    let mut seen = Vec::new();
    {
        let here = ctx.locals_len();
        let defs = ctx.cx().def_count();
        let made = plan_split(
            ctx,
            &mut rows,
            &mut plan,
            (Column::Top, &ty),
            lines.clone(),
            (&mut known, &mut seen),
        );
        ctx.cx_mut().truncate_defs(defs);
        ctx.truncate_locals(here);
        made?;
    }
    if let Some(row) = plan.reached.iter().position(|count| *count == 0) {
        let pat = cases.get(row).map(|case| case.pat);
        let pat = pat.ok_or(ElabError::Core(CoreError::BadId))?;
        return Err(never_taken(ctx, pat));
    }
    if let Some(missing) = plan.missing.take() {
        return Err(no_row(ctx, &missing, at));
    }

    // 2. The body of each row reached on two paths, once.
    let mut joins: Vec<Option<Join>> = Vec::with_capacity(cases.len());
    for (row, case) in cases.iter().enumerate() {
        let twice = plan.reached.get(row).is_some_and(|count| *count >= 2);
        let params = plan.params.get_mut(row).and_then(Option::take);
        let join = match (twice, params) {
            (true, Some(params)) => Some(join_body(ctx, shape, case, params?, &mut *rest)?),
            _ => None,
        };
        joins.push(join);
    }

    // 3. The tree.
    let mut build = Build {
        rows,
        joins,
        known: Vec::new(),
        rest,
    };
    let term = split_build(ctx, &mut build, shape, (Column::Top, &ty), lines, at)?;
    for join in build.joins.into_iter().flatten() {
        let params = u32::try_from(join.params.len()).unwrap_or(u32::MAX);
        ctx.note_join(join.copies, params);
    }
    Ok(term)
}

/// LUS2056 where the two sides of an or-pattern bind other names: each side
/// binds every name of the row (`lang.md` 2.6).
fn same_names<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, rec: u32) -> Elab<'r, ()> {
    if rec >= MAX_DEPTH {
        return Err(ElabError::Core(CoreError::TooDeep));
    }
    match ctx.pat(pat) {
        Pat::Or { left, right } => {
            let names =
                |ctx: &Ctx<'_, 'r>, pat| ctx.ast().map_or(Vec::new(), |ast| ast.pattern_names(pat));
            let one = names(ctx, left);
            let other = names(ctx, right);
            let lone = one
                .iter()
                .find(|name| !other.iter().any(|found| found.sym == name.sym))
                .map(|name| (*name, right))
                .or_else(|| {
                    other
                        .iter()
                        .find(|name| !one.iter().any(|found| found.sym == name.sym))
                        .map(|name| (*name, left))
                });
            if let Some((name, without)) = lone {
                let text = ctx.text(name.sym).to_string();
                let loc = ctx.loc_of_span(name.span);
                let other_side = ctx.origin_of_pat(without);
                let other_side = ctx.loc(other_side);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::OR_PATTERN_BINDS_OTHER_NAMES,
                        loc,
                        format!(
                            "`{text}` is bound on one side of `|` and not on the other: both \
                             sides bind the same names"
                        ),
                    )
                    .with_data("name", Data::str(text.clone()))
                    .with_note(other_side, format!("this side does not bind `{text}`")),
                ));
            }
            same_names(ctx, left, rec.saturating_add(1))?;
            same_names(ctx, right, rec.saturating_add(1))
        }
        Pat::As { pat, .. } => same_names(ctx, pat, rec.saturating_add(1)),
        Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
            for field in fields_of_range(ctx, fields) {
                same_names(ctx, field.pat, rec.saturating_add(1))?;
            }
            Ok(())
        }
        Pat::Error | Pat::Wildcard | Pat::Name(_) => Ok(()),
    }
}

// ---- lines ------------------------------------------------------------------

/// Adds `pat`, on `column`, to what a line still tests: a name binds the
/// column, `_` tests nothing, `as` binds the column and tests its pattern.
fn push<'r>(ctx: &mut Ctx<'_, 'r>, line: &mut Line, column: Column, pat: PatId) -> Elab<'r, ()> {
    match ctx.pat(pat) {
        Pat::Wildcard => Ok(()),
        Pat::Name(name) => {
            line.binds.push((name, column));
            Ok(())
        }
        Pat::As { pat: inner, name } => {
            line.binds.push((name, column));
            push(ctx, line, column, inner)
        }
        Pat::Ctor { .. } | Pat::Tuple(_) | Pat::Or { .. } => {
            line.pending.push((column, pat));
            Ok(())
        }
        // A file the parser could not read is not checked.
        Pat::Error => {
            let origin = ctx.origin_of_pat(pat);
            let loc = ctx.loc(origin);
            Err(ElabError::never_reached(
                loc,
                "a pattern the parser could not read",
            ))
        }
    }
}

/// The sides of an or-pattern, left to right.
fn alternatives<'r>(ctx: &Ctx<'_, 'r>, pat: PatId) -> Vec<PatId> {
    let mut out = Vec::new();
    let mut todo = vec![pat];
    while let Some(next) = todo.pop() {
        match ctx.pat(next) {
            Pat::Or { left, right } => {
                todo.push(right);
                todo.push(left);
            }
            _ => out.push(next),
        }
    }
    out
}

/// The line once for each side of the or-pattern it tests at `index`, each
/// side in its place.
fn expand<'r>(ctx: &mut Ctx<'_, 'r>, line: &Line, index: usize) -> Elab<'r, Vec<Line>> {
    let Some((column, pat)) = line.pending.get(index).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let before = line.pending.get(..index).unwrap_or(&[]);
    let after = line.pending.get(index.saturating_add(1)..).unwrap_or(&[]);
    let mut out = Vec::new();
    for side in alternatives(ctx, pat) {
        let mut one = Line {
            row: line.row,
            pending: before.to_vec(),
            binds: line.binds.clone(),
        };
        push(ctx, &mut one, column, side)?;
        one.pending.extend_from_slice(after);
        out.push(one);
    }
    Ok(out)
}

/// The lines with every or-pattern on `column` expanded, in order.
fn expand_at<'r>(ctx: &mut Ctx<'_, 'r>, lines: Vec<Line>, column: Column) -> Elab<'r, Vec<Line>> {
    let mut out = Vec::with_capacity(lines.len());
    let mut todo: Vec<Line> = lines.into_iter().rev().collect();
    while let Some(line) = todo.pop() {
        let found = line
            .pending
            .iter()
            .position(|(at, pat)| *at == column && matches!(ctx.pat(*pat), Pat::Or { .. }));
        match found {
            Some(index) => {
                let sides = expand(ctx, &line, index)?;
                todo.extend(sides.into_iter().rev());
            }
            None => out.push(line),
        }
    }
    Ok(out)
}

/// The first line's first pattern, with its or-patterns expanded until it
/// is a constructor or a tuple, or the line is done: where the tree tests
/// next.
fn settle_first<'r>(ctx: &mut Ctx<'_, 'r>, mut lines: Vec<Line>) -> Elab<'r, Vec<Line>> {
    for _ in 0..MAX_DEPTH {
        let Some(first) = lines.first() else {
            return Ok(lines);
        };
        let or = first
            .pending
            .first()
            .is_some_and(|(_, pat)| matches!(ctx.pat(*pat), Pat::Or { .. }));
        if !or {
            return Ok(lines);
        }
        let sides = expand(ctx, first, 0)?;
        lines.splice(0..1, sides);
    }
    Err(ElabError::Core(CoreError::TooDeep))
}

/// The pattern a line tests on `column`, if any.
fn at_column(line: &Line, column: Column) -> Option<PatId> {
    line.pending
        .iter()
        .find(|(at, _)| *at == column)
        .map(|(_, pat)| *pat)
}

/// The constructor each line takes on `column`, or `None` for a line that
/// tests nothing there.
fn heads<'r>(
    ctx: &mut Ctx<'_, 'r>,
    lines: &[Line],
    column: Column,
    type_con: TypeConId,
) -> Elab<'r, Vec<Option<CtorId>>> {
    let mut out = Vec::with_capacity(lines.len());
    for line in lines {
        let Some(pat) = at_column(line, column) else {
            out.push(None);
            continue;
        };
        match ctx.pat(pat) {
            Pat::Ctor { name, .. } => match visible_ctor(ctx, type_con, name) {
                Some(ctor) => out.push(Some(ctor)),
                None => return Err(no_such_constructor(ctx, type_con, name)),
            },
            Pat::Tuple(_) => return Err(not_this_pattern(ctx, pat, "a tuple pattern")),
            _ => return Err(ElabError::Core(CoreError::Malformed)),
        }
    }
    Ok(out)
}

/// Whether every line that tests `column` there has a tuple pattern.
fn tuple_heads<'r>(ctx: &mut Ctx<'_, 'r>, lines: &[Line], column: Column) -> Elab<'r, ()> {
    for line in lines {
        let Some(pat) = at_column(line, column) else {
            continue;
        };
        match ctx.pat(pat) {
            Pat::Tuple(_) => {}
            Pat::Ctor { name, .. } => return Err(no_constructor_of_a_tuple(ctx, name)),
            _ => return Err(ElabError::Core(CoreError::Malformed)),
        }
    }
    Ok(())
}

/// The lines that reach the branch of `ctor` on `column`, whose fields are
/// the locals at `fields`: a line that takes `ctor` tests its field
/// patterns there first, a line that tests nothing on the column goes on as
/// it is, and a line that takes another constructor is not there.
/// `ctor` is `None` for a tuple.
fn specialize<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rows: &mut Rows<'_, '_, 'r>,
    (lines, heads): (&[Line], Option<&[Option<CtorId>]>),
    column: Column,
    ctor: Option<CtorId>,
    (binders, fields): (&[Binder], &[Lvl]),
) -> Elab<'r, Vec<Line>> {
    let mut out = Vec::with_capacity(lines.len());
    for (at, line) in lines.iter().enumerate() {
        let head = heads.and_then(|heads| heads.get(at).copied().flatten());
        let Some(pat) = at_column(line, column) else {
            out.push(line.clone());
            continue;
        };
        if heads.is_some() && head != ctor {
            continue;
        }
        let shown = match ctor {
            Some(ctor) => Shown::Ctor(ctor),
            None => Shown::Tuple,
        };
        let slots = rows.slots_of(ctx, pat, binders, shown)?;
        let mut one = Line {
            row: line.row,
            pending: Vec::new(),
            binds: line.binds.clone(),
        };
        for (slot, level) in slots.iter().zip(fields) {
            if let Some(inner) = slot {
                push(ctx, &mut one, Column::Field(*level), *inner)?;
            }
        }
        one.pending.extend(
            line.pending
                .iter()
                .filter(|(found, _)| *found != column)
                .copied(),
        );
        out.push(one);
    }
    Ok(out)
}

impl<'r> Rows<'_, '_, 'r> {
    /// Which pattern each field of `pat` takes, read once.
    fn slots_of(
        &mut self,
        ctx: &mut Ctx<'_, 'r>,
        pat: PatId,
        binders: &[Binder],
        shown: Shown,
    ) -> Elab<'r, Vec<Option<PatId>>> {
        if let Some((_, slots)) = self.slots.iter().find(|(found, _)| *found == pat) {
            return Ok(slots.clone());
        }
        let written = fields_of(ctx, pat);
        let slots = match_fields(ctx, binders, &written, pat, shown)?;
        self.slots.push((pat, slots.clone()));
        Ok(slots)
    }

    /// The type of a column where it stands.
    fn column_type(&self, ctx: &Ctx<'_, 'r>, column: Column) -> Elab<'r, Value<'r>> {
        match column {
            Column::Top => Ok(self.top.subject.ty),
            Column::Field(level) => ctx
                .local_at(level)
                .map(|local| local.ty)
                .ok_or(ElabError::Core(CoreError::BadId)),
        }
    }
}

/// The value a column has on this path: the constructor of the split above
/// that took it apart, or the column itself.
fn column_value<'r>(
    top: &Shape<'_, 'r>,
    known: &[(Column, Value<'r>)],
    column: Column,
) -> Value<'r> {
    if let Some((_, value)) = known.iter().rev().find(|(found, _)| *found == column) {
        return *value;
    }
    match column {
        Column::Top => top.inner_value,
        Column::Field(level) => Value::var(level),
    }
}

// ---- the plan ---------------------------------------------------------------

/// The plan of the tree below a node.
fn plan_node<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rows: &mut Rows<'_, '_, 'r>,
    plan: &mut Plan<'r>,
    lines: Vec<Line>,
    (known, seen): Path<'_, 'r>,
) -> Elab<'r, ()> {
    let lines = settle_first(ctx, lines)?;
    let Some(first) = lines.first() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some((column, _)) = first.pending.first().copied() else {
        let first = first.clone();
        return plan_leaf(ctx, rows, plan, &first, known);
    };
    let ty = rows.column_type(ctx, column)?;
    let ty = ctx.force(&ty)?;
    plan_split(ctx, rows, plan, (column, &ty), lines, (known, seen))
}

/// One leaf of the plan: the row counts it, and its first leaf says its
/// parameters.
fn plan_leaf<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rows: &Rows<'_, '_, 'r>,
    plan: &mut Plan<'r>,
    line: &Line,
    known: &[(Column, Value<'r>)],
) -> Elab<'r, ()> {
    if let Some(count) = plan.reached.get_mut(line.row) {
        *count = count.saturating_add(1);
    }
    if plan.params.get(line.row).is_some_and(Option::is_none) {
        let params = params_at(ctx, rows, line, known);
        if let Some(slot) = plan.params.get_mut(line.row) {
            *slot = Some(params);
        }
    }
    Ok(())
}

/// The parameters of a row at one of its leaves: each name the row binds,
/// in the order the source writes them, with its type written at the depth
/// of the `Match` under the names before it. A type that names a local of
/// the leaf that is no earlier name has no such writing, and the row cannot
/// share its body (LUS2056).
fn params_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rows: &Rows<'_, '_, 'r>,
    line: &Line,
    known: &[(Column, Value<'r>)],
) -> Elab<'r, Vec<Param>> {
    let case = rows
        .cases
        .get(line.row)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let names = ctx
        .ast()
        .map_or(Vec::new(), |ast| ast.pattern_names(case.pat));
    let depth = ctx.depth();
    let base = rows.depth;
    let mut values: Vec<Value<'r>> = Vec::with_capacity(names.len());
    let mut params = Vec::with_capacity(names.len());
    for (j, name) in names.iter().enumerate() {
        let column = line
            .binds
            .iter()
            .find(|(bound, _)| bound.sym == name.sym)
            .map(|(_, column)| *column)
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        let value = column_value(rows.top, known, column);
        let ty = rows.column_type(ctx, column)?;
        let written = quote(ctx.cx_mut(), depth, &ty, QuoteMode::Folded)?;
        let earlier = values.clone();
        let under = u32::try_from(j).unwrap_or(u32::MAX);
        let moved = lus_core::weaken::rename(ctx.cx_mut(), written, depth, &mut |Ix(ix)| {
            let level = depth
                .0
                .checked_sub(ix.saturating_add(1))
                .ok_or(CoreError::BadId)?;
            let target = base.0.saturating_add(under);
            if level < base.0 {
                return Ok(Ix(target.saturating_sub(level.saturating_add(1))));
            }
            let named = earlier.iter().position(|found| {
                matches!(found, Value::Rigid(Head::Var(at), spine) if at.0 == level && spine.is_empty())
            });
            match named {
                Some(k) => {
                    let k = u32::try_from(k).unwrap_or(u32::MAX);
                    Ok(Ix(under.saturating_sub(k.saturating_add(1))))
                }
                None => Err(CoreError::Malformed),
            }
        });
        let ty = match moved {
            Ok(ty) => ty,
            Err(CoreError::Malformed) => return Err(names_a_field(ctx, *name, case.pat)),
            Err(other) => return Err(ElabError::Core(other)),
        };
        values.push(value);
        params.push(Param { name: *name, ty });
    }
    Ok(params)
}

/// The plan of the split on `column`, whose type is `ty`, forced.
fn plan_split<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rows: &mut Rows<'_, '_, 'r>,
    plan: &mut Plan<'r>,
    (column, ty): (Column, &Value<'r>),
    lines: Vec<Line>,
    (known, seen): Path<'_, 'r>,
) -> Elab<'r, ()> {
    let lines = expand_at(ctx, lines, column)?;
    let origin = rows.top.subject.origin;
    match ty {
        Value::TypeCon(type_con, applied, levels) => {
            let (type_con, levels) = (*type_con, *levels);
            let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
            let (Some(given), Some(indices)) = (applied.get(..arity), applied.get(arity..)) else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let (given, indices) = (given.to_vec(), indices.to_vec());
            let params = Params::of(ctx, (type_con, levels), &given);
            let heads = heads(ctx, &lines, column, type_con)?;
            let mut unnamed = Vec::new();
            for ctor in &decl.ctors {
                if !matches!(probe(ctx, *ctor, params, &indices, origin)?, Fit::Yes) {
                    continue;
                }
                if !heads.contains(&Some(*ctor)) {
                    unnamed.push(*ctor);
                    continue;
                }
                let here = ctx.locals_len();
                let defs = ctx.cx().def_count();
                let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
                    let binders = field_binders(ctx, *ctor)?;
                    let fields = open_plain(ctx, &binders, params.env)?;
                    let values: Vec<Value> =
                        fields.iter().map(|level| Value::var(*level)).collect();
                    let answer = index_answer(ctx, *ctor, params, &values, &indices, origin)?;
                    let mut whole = given.clone();
                    whole.extend(values.iter().cloned());
                    let applied = Value::Ctor(*ctor, ctx.cx().region().run(whole), levels);
                    if let Answer::Yes { stuck: false, .. } = answer {
                        define_column(ctx, rows.top, column, applied)?;
                    }
                    let spec = specialize(
                        ctx,
                        rows,
                        (&lines, Some(&heads)),
                        column,
                        Some(*ctor),
                        (&binders, &fields),
                    )?;
                    known.push((column, applied));
                    seen.push((column, Seen::Ctor(*ctor, fields)));
                    let made = plan_node(ctx, rows, plan, spec, (&mut *known, &mut *seen));
                    known.pop();
                    seen.pop();
                    made
                })(ctx);
                ctx.cx_mut().truncate_defs(defs);
                ctx.truncate_locals(here);
                made?;
            }
            if let Some(first) = unnamed.first() {
                let rest: Vec<Line> = lines
                    .iter()
                    .zip(&heads)
                    .filter(|(_, head)| head.is_none())
                    .map(|(line, _)| line.clone())
                    .collect();
                if rest.is_empty() {
                    if plan.missing.is_none() {
                        seen.push((column, Seen::Ctor(*first, Vec::new())));
                        plan.missing = Some(render(ctx, seen, Column::Top, 0));
                        seen.pop();
                    }
                } else {
                    plan_node(ctx, rows, plan, rest, (known, seen))?;
                }
            }
            Ok(())
        }
        Value::TupleTy(closure, _) => {
            tuple_heads(ctx, &lines, column)?;
            let binders = match ctx.cx().store().telescope(closure.telescope) {
                Some(found) => found.to_vec(),
                None => return Err(ElabError::Core(CoreError::BadId)),
            };
            let here = ctx.locals_len();
            let defs = ctx.cx().def_count();
            let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
                let fields = open_plain(ctx, &binders, closure.env)?;
                let values: Vec<Value> = fields.iter().map(|level| Value::var(*level)).collect();
                let applied = Value::Tuple(
                    Lazy::ready(ctx.cx().region(), *ty),
                    ctx.cx().region().run_of(&values),
                );
                define_column(ctx, rows.top, column, applied)?;
                let spec =
                    specialize(ctx, rows, (&lines, None), column, None, (&binders, &fields))?;
                known.push((column, applied));
                seen.push((column, Seen::Tuple(fields)));
                let made = plan_node(ctx, rows, plan, spec, (&mut *known, &mut *seen));
                known.pop();
                seen.pop();
                made
            })(ctx);
            ctx.cx_mut().truncate_defs(defs);
            ctx.truncate_locals(here);
            made
        }
        other => Err(no_constructors(ctx, other, origin)),
    }
}

/// The fields of a constructor or a tuple as `Bound` locals with their own
/// names: what the plan needs of them.
fn open_plain<'r>(ctx: &mut Ctx<'_, 'r>, binders: &[Binder], outer: Env<'r>) -> Elab<'r, Vec<Lvl>> {
    let mut env = outer;
    let mut levels = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let level = ctx.push_bound(None, binder.name, ty, Some(binder.mark_shim()));
        env = env.push(ctx.cx().region(), Value::var(level));
        levels.push(level);
    }
    Ok(levels)
}

/// In the plan, the column is the constructor the split took: a field nothing
/// defined is, and the scrutinee is as its branch defines it.
fn define_column<'r>(
    ctx: &mut Ctx<'_, 'r>,
    top: &Shape<'_, 'r>,
    column: Column,
    applied: Value<'r>,
) -> Elab<'r, ()> {
    match column {
        Column::Top => {
            define_scrutinee(ctx, top, applied)?;
        }
        Column::Field(level) => {
            if ctx.cx().def(level).is_none() {
                ctx.cx_mut().push_def(level, applied);
            }
        }
    }
    Ok(())
}

/// A value no row takes, as a pattern: the constructor each split on the
/// way took, and `_` for a column no split took.
fn render<'r>(ctx: &Ctx<'_, 'r>, seen: &[(Column, Seen)], column: Column, rec: u32) -> String {
    if rec >= MAX_PATH {
        return "_".to_string();
    }
    let Some((_, found)) = seen.iter().rev().find(|(at, _)| *at == column) else {
        return "_".to_string();
    };
    let inner = |fields: &[Lvl]| -> Vec<String> {
        fields
            .iter()
            .map(|level| render(ctx, seen, Column::Field(*level), rec.saturating_add(1)))
            .collect()
    };
    match found {
        Seen::Ctor(ctor, fields) => {
            let name = ctor_text(ctx, *ctor);
            let parts = inner(fields);
            if parts.iter().all(|part| part == "_") {
                format!(".{name}")
            } else {
                format!(".{name}({})", parts.join(", "))
            }
        }
        Seen::Tuple(fields) => format!("({})", inner(fields).join(", ")),
    }
}

// ---- the build --------------------------------------------------------------

/// The body of a row reached on two paths, once: at the depth of the
/// `Match`, under the names the row binds, against the type of the `match`
/// at the scrutinee as it is (`lang.md` 2.6).
fn join_body<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    case: &Case,
    params: Vec<Param>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, Join> {
    let here = ctx.locals_len();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = shape.env_match;
        for param in &params {
            let ty = ctx.eval_in(&env, param.ty)?;
            let name = ctx.name(param.name.sym);
            let level = ctx.push_bound(Some(param.name.sym), name, ty, None);
            env = env.push(ctx.cx().region(), Value::var(level));
        }
        let expected = shape.expected(ctx, &shape.inner_value)?;
        body_of(ctx, shape, (case, here), &expected, rest)
    })(ctx);
    ctx.truncate_locals(here);
    Ok(Join {
        body: made?,
        params,
        copies: Vec::new(),
    })
}

/// The tree below a node.
fn build_node<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    lines: Vec<Line>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let lines = settle_first(ctx, lines)?;
    let Some(first) = lines.first() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (column, pat) = match first.pending.first().copied() {
        None => {
            let first = first.clone();
            return build_leaf(ctx, build, &first, expected);
        }
        Some(found) => found,
    };
    let Column::Field(level) = column else {
        // Only the root splits the scrutinee.
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(ix) = level.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_pat(pat);
    let term = ctx.add(Term::Var(ix), origin);
    let ty = build.rows.column_type(ctx, column)?;
    let subject = Subject {
        term,
        ty,
        origin,
        from_field: true,
        place: None,
    };
    let outer = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let mut lines = Some(lines);
    let made = walk_with(
        ctx,
        subject,
        origin,
        Some(expected),
        &mut |ctx, shape, ty| {
            let lines = lines.take().ok_or(ElabError::Core(CoreError::Malformed))?;
            split_build(ctx, build, shape, (column, ty), lines, origin)
        },
    );
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(outer);
    Ok(made?.0)
}

/// The `Match` of the split on `column`, whose shape is `shape` and whose
/// type is `ty`, forced.
fn split_build<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    shape: &Shape<'_, 'r>,
    (column, ty): (Column, &Value<'r>),
    lines: Vec<Line>,
    at: Origin,
) -> Elab<'r, TermId> {
    let lines = expand_at(ctx, lines, column)?;
    let origin = shape.subject.origin;
    match ty {
        Value::TypeCon(type_con, applied, levels) => {
            let (type_con, levels) = (*type_con, *levels);
            let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
            let (Some(given), Some(indices)) = (applied.get(..arity), applied.get(arity..)) else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let (given, indices) = (given.to_vec(), indices.to_vec());
            let params = Params::of(ctx, (type_con, levels), &given);
            let ctors = decl.ctors.clone();
            let mut fits = Vec::with_capacity(ctors.len());
            for ctor in &ctors {
                fits.push(probe(ctx, *ctor, params, &indices, origin)?);
            }
            let heads = heads(ctx, &lines, column, type_con)?;
            let mut made: Vec<(usize, BranchData)> = Vec::new();
            let mut unnamed = false;
            for (position, ctor) in ctors.iter().enumerate() {
                if !matches!(fits.get(position), Some(Fit::Yes)) {
                    continue;
                }
                let Some(first) = heads.iter().position(|head| *head == Some(*ctor)) else {
                    unnamed = true;
                    continue;
                };
                let pat = lines
                    .get(first)
                    .and_then(|line| at_column(line, column))
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                let data = branch_build(
                    ctx,
                    build,
                    shape,
                    (column, *ctor, pat),
                    (params, &indices),
                    (&lines, &heads),
                )?;
                made.push((position, data));
            }
            let default = if unnamed {
                let rest: Vec<Line> = lines
                    .iter()
                    .zip(&heads)
                    .filter(|(_, head)| head.is_none())
                    .map(|(line, _)| line.clone())
                    .collect();
                let expected = shape.expected(ctx, &shape.inner_value)?;
                Some(build_node(ctx, build, rest, &expected)?)
            } else {
                None
            };
            assemble(
                ctx,
                shape,
                (type_con, applied, params),
                (&ctors, &fits),
                (made, default),
                at,
            )
        }
        Value::TupleTy(closure, _) => {
            tuple_heads(ctx, &lines, column)?;
            let pat = lines
                .iter()
                .find_map(|line| at_column(line, column))
                .ok_or(ElabError::Core(CoreError::Malformed))?;
            let data = tuple_build(ctx, build, shape, (column, pat), closure, &lines)?;
            let range = ctx.cx_mut().store_mut().add_branches(&[data]);
            let id = ctx.cx_mut().store_mut().add_match(MatchData {
                omitted: TermRange::empty(),
                scrutinee: shape.scrutinee,
                type_con: None,
                motive_name: shape.motive_name,
                motive: shape.motive_term,
                branches: range,
                default: None,
                place: None,
                of: None,
                respects: None,
                invert: None,
            });
            Ok(ctx.add(Term::Match(id), at))
        }
        other => Err(no_constructors(ctx, other, origin)),
    }
}

/// The fields of a split as `Bound` locals that no name of the source
/// reaches: the rows name them at their leaves. Each stays in the value,
/// reached by its path where the scrutinee is a path, as a field a pattern
/// leaves out does (`lang.md` 2.6, 2.10).
fn open_fields_of_split<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    binders: &[Binder],
    outer: Env<'r>,
    pat: PatId,
) -> Elab<'r, (Vec<Lvl>, Vec<Name>)> {
    let erased = shape.subject.place.is_some() || subject_at_zero(ctx, shape.subject.term);
    let path = shape.text.clone();
    let origin = ctx.origin_of_pat(pat);
    let at = ctx.loc(origin);
    let mut env = outer;
    let mut levels = Vec::with_capacity(binders.len());
    let mut names = Vec::with_capacity(binders.len());
    for binder in binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let name = match &path {
            Some(path) => {
                let field = ctx.text_of(binder.name);
                ctx.made_name(&format!("{path}.{field}"))
            }
            None => binder.name,
        };
        let level = ctx.push_bound(None, name, ty, Some(binder.mark_shim()));
        if erased {
            ctx.hold_out_of_hand();
        }
        ctx.set_anonymous(Anonymous::Pattern {
            field: binder.name,
            at,
            left_out: true,
        });
        env = env.push(ctx.cx().region(), Value::var(level));
        levels.push(level);
        names.push(name);
    }
    Ok((levels, names))
}

/// One branch of a split: its fields, what index unification teaches, the
/// definition of the column, and the tree below. `pat` is the first pattern
/// that takes the constructor, where the branch is said to stand.
fn branch_build<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    shape: &Shape<'_, 'r>,
    (column, ctor, pat): (Column, CtorId, PatId),
    (params, indices): (Params<'_, 'r>, &[Value<'r>]),
    (lines, heads): (&[Line], &[Option<CtorId>]),
) -> Elab<'r, BranchData> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let binders = field_binders(ctx, ctor)?;
        let (fields, names) = open_fields_of_split(ctx, shape, &binders, params.env, pat)?;
        let values: Vec<Value> = fields.iter().map(|level| Value::var(*level)).collect();
        hold_fields(ctx, shape, &binders, &values, pat)?;
        let left: Vec<(usize, Lvl)> = fields.iter().copied().enumerate().collect();
        keep_left_out(ctx, shape, &left)?;
        let answer = index_answer(ctx, ctor, params, &values, indices, shape.subject.origin)?;
        let mut whole = Vec::with_capacity(params.values.len().saturating_add(values.len()));
        whole.extend(params.values.iter().cloned());
        whole.extend(values.iter().cloned());
        let applied = Value::Ctor(ctor, ctx.cx().region().run(whole), params.levels);
        let (known, owed, refined, trace) = match answer {
            Answer::Yes {
                trace,
                stuck: false,
                ..
            } => {
                let computed = fields_of_the_value(ctx, shape, Some(ctor), &values)?;
                let refines = refines_the_name(ctx, shape);
                let known = define_scrutinee(ctx, shape, applied)?;
                let owed = Owed {
                    ty: shape.subject.ty,
                    left: shape.value,
                    written: Some((shape.scrutinee, shape.depth_match)),
                    right: applied,
                };
                (known, vec![owed], refines || computed, trace)
            }
            Answer::No(..) => return Err(ElabError::Core(CoreError::Malformed)),
            Answer::Yes { trace, open, .. } => {
                let owed = open.into_iter().map(OpenEquation::owed).collect();
                (shape.inner_value, owed, false, trace)
            }
        };
        let expected = shape.expected(ctx, &known)?;
        let hypotheses = push_hypotheses(ctx, &owed, pat, refined)?;
        let spec = specialize(
            ctx,
            &mut build.rows,
            (lines, Some(heads)),
            column,
            Some(ctor),
            (&binders, &fields),
        )?;
        build.known.push((column, applied));
        let mut spec = Some(spec);
        let body = stated_in_branch(ctx, shape, &applied, &mut |ctx| {
            let spec = spec.take().ok_or(ElabError::Core(CoreError::Malformed))?;
            build_node(ctx, build, spec, &expected)
        });
        build.known.pop();
        Ok((names, hypotheses, body?, trace))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, hypotheses, body, trace) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
    let trace = ctx.cx_mut().store_mut().add_steps(&trace);
    Ok(BranchData {
        ctor: Some(ctor),
        names,
        hypotheses,
        body,
        trace,
    })
}

/// The one branch of a split on a tuple.
fn tuple_build<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    shape: &Shape<'_, 'r>,
    (column, pat): (Column, PatId),
    closure: &Closure<'r>,
    lines: &[Line],
) -> Elab<'r, BranchData> {
    let binders = match ctx.cx().store().telescope(closure.telescope) {
        Some(found) => found.to_vec(),
        None => return Err(ElabError::Core(CoreError::BadId)),
    };
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let (fields, names) = open_fields_of_split(ctx, shape, &binders, closure.env, pat)?;
        let values: Vec<Value> = fields.iter().map(|level| Value::var(*level)).collect();
        hold_fields(ctx, shape, &binders, &values, pat)?;
        let left: Vec<(usize, Lvl)> = fields.iter().copied().enumerate().collect();
        keep_left_out(ctx, shape, &left)?;
        let ty = shape.subject.ty;
        let applied = Value::Tuple(
            Lazy::ready(ctx.cx().region(), ty),
            ctx.cx().region().run_of(&values),
        );
        let computed = fields_of_the_value(ctx, shape, None, &values)?;
        let refines = refines_the_name(ctx, shape);
        let known = define_scrutinee(ctx, shape, applied)?;
        let expected = shape.expected(ctx, &known)?;
        let owed = Owed {
            ty: shape.subject.ty,
            left: shape.value,
            written: Some((shape.scrutinee, shape.depth_match)),
            right: applied,
        };
        let hypotheses = push_hypotheses(ctx, &[owed], pat, refines || computed)?;
        let spec = specialize(
            ctx,
            &mut build.rows,
            (lines, None),
            column,
            None,
            (&binders, &fields),
        )?;
        build.known.push((column, applied));
        let body = build_node(ctx, build, spec, &expected);
        build.known.pop();
        Ok((names, hypotheses, body?))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, hypotheses, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
    Ok(BranchData {
        trace: TermRange::empty(),
        ctor: None,
        names,
        hypotheses,
        body,
    })
}

/// A leaf: the body of its row with the names the row binds, or a copy of
/// the body the row shares.
fn build_leaf<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    line: &Line,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let mut binds = Vec::with_capacity(line.binds.len());
    for (name, column) in &line.binds {
        let value = column_value(build.rows.top, &build.known, *column);
        let ty = build.rows.column_type(ctx, *column)?;
        binds.push((*name, ty, value));
    }
    if build.joins.get(line.row).is_some_and(|join| join.is_some()) {
        return copy_leaf(ctx, build, line.row, &binds);
    }
    let case = build
        .rows
        .cases
        .get(line.row)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let top = build.rows.top;
    let rest = &mut *build.rest;
    let first = ctx.locals_len();
    with_binds(ctx, &binds, &mut |ctx| {
        body_of(ctx, top, (case, first), expected, &mut *rest)
    })
}

/// `body` with each name of `binds` in scope as the value it names, as `as`
/// names one (`lang.md` 2.6).
fn with_binds<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binds: &[(Ident, Value<'r>, Value<'r>)],
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    match binds.split_first() {
        None => body(ctx),
        Some(((name, ty, value), later)) => with_as(ctx, Some(*name), (ty, value), &mut |ctx| {
            with_binds(ctx, later, body)
        }),
    }
}

/// The copy of a shared body at a leaf: one `Let` for each name, of the
/// value it names here, around the body moved past the locals of the leaf.
/// Each name has the type the body was checked with, or LUS2056 says it.
fn copy_leaf<'r>(
    ctx: &mut Ctx<'_, 'r>,
    build: &mut Build<'_, '_, '_, '_, 'r>,
    row: usize,
    binds: &[(Ident, Value<'r>, Value<'r>)],
) -> Elab<'r, TermId> {
    let Some(Some(join)) = build.joins.get(row) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let (body, params) = (join.body, join.params.clone());
    let base = build.rows.depth;
    let depth = ctx.depth();
    let by = depth
        .0
        .checked_sub(base.0)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let origin = build.rows.top.subject.origin;
    let mut env = build.rows.top.env_match;
    let mut args = Vec::with_capacity(params.len());
    for param in &params {
        let (_, ty, value) = binds
            .iter()
            .find(|(name, ..)| name.sym == param.name.sym)
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        let want = ctx.eval_in(&env, param.ty)?;
        if !crate::call::converts_as_is(ctx, ty, &want)? {
            return Err(two_types(ctx, param.name, ty, &want));
        }
        env = env.push(ctx.cx().region(), *value);
        args.push(*value);
    }
    let count = u32::try_from(params.len()).unwrap_or(u32::MAX);
    let shift = |under: u32| {
        move |Ix(ix): Ix| -> Result<Ix, CoreError> {
            if ix < under {
                Ok(Ix(ix))
            } else {
                Ok(Ix(ix.checked_add(by).ok_or(CoreError::TooDeep)?))
            }
        }
    };
    let mut term = lus_core::weaken::rename(
        ctx.cx_mut(),
        body,
        Lvl(base.0.saturating_add(count)),
        &mut shift(count),
    )?;
    for (j, (param, value)) in params.iter().zip(&args).enumerate().rev() {
        let j = u32::try_from(j).unwrap_or(u32::MAX);
        let ty = lus_core::weaken::rename(
            ctx.cx_mut(),
            param.ty,
            Lvl(base.0.saturating_add(j)),
            &mut shift(j),
        )?;
        let value = quote(
            ctx.cx_mut(),
            Lvl(depth.0.saturating_add(j)),
            value,
            QuoteMode::Folded,
        )?;
        let name = ctx.name(param.name.sym);
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name,
            ty,
            written: Written::None,
            value,
            body: term,
        });
        term = ctx.add(Term::Let(id), origin);
    }
    if let Some(Some(join)) = build.joins.get_mut(row) {
        join.copies.push(term);
    }
    Ok(term)
}

// ---- errors -----------------------------------------------------------------

/// LUS2003: a row that no value reaches, since the rows before it take
/// every value it matches (`lang.md` 2.6).
fn never_taken<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId) -> ElabError<'r> {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    let text = pattern_text(ctx, pat);
    ElabError::of(
        Diagnostic::new(
            codes::UNREACHABLE_BRANCH,
            loc,
            format!(
                "this branch can never be taken: the branches before it take every value \
                 `{text}` matches"
            ),
        )
        .with_data("covered_by", Data::str("the branches before it")),
    )
}

/// LUS2014: a value that no row takes, written as a pattern.
fn no_row<'r>(ctx: &mut Ctx<'_, 'r>, missing: &str, at: Origin) -> ElabError<'r> {
    let loc = ctx.loc(at);
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_HAS_NO_BRANCH,
            loc,
            format!("`{missing}` fits here and has no branch"),
        )
        .with_data(
            "constructors",
            Data::List(vec![Data::Str(missing.to_string())]),
        ),
    )
}

/// LUS2056: a name of a row reached on two paths whose type names a field
/// the row does not bind, so the body the paths share cannot have it.
fn names_a_field<'r>(ctx: &mut Ctx<'_, 'r>, name: Ident, pat: PatId) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let origin = ctx.origin_of_pat(pat);
    let row = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::OR_PATTERN_BINDS_OTHER_NAMES,
            loc,
            format!(
                "the type of `{text}` names a field this branch does not bind, and the branch \
                 is reached on two paths: bind that field by a name"
            ),
        )
        .with_data("name", Data::str(text))
        .with_note(
            row,
            "this branch is reached on two paths, and shares its body",
        ),
    )
}

/// LUS2056: a name of a row reached on two paths with one type on a path and
/// another on the first one.
fn two_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    here: &Value<'r>,
    first: &Value<'r>,
) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let names = ctx.names();
    let here = ctx.show(here, &names);
    let first = ctx.show(first, &names);
    ElabError::of(
        Diagnostic::new(
            codes::OR_PATTERN_BINDS_OTHER_NAMES,
            loc,
            format!(
                "`{text}` is a `{here}` on one path and a `{first}` on another: a name of a \
                 branch reached on two paths has one type"
            ),
        )
        .with_data("name", Data::str(text))
        .with_data("types", Data::List(vec![Data::Str(here), Data::Str(first)])),
    )
}
