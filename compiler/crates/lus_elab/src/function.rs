//! Function types and functions, and which binders are implicit
//! (`lang.md` 2.3).
//!
//! The implicit test reads the text of the signature and never what
//! unification found, so a call is written the same way wherever it stands.
//! Constructors and tuple types ask the same question, so [`implicit_binders`]
//! is where it is answered once.

use lus_core::class::Class4;
use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, LevelId, Mark, Name, TelescopeId, TermId, TypeConId};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{Binder, PiClass, Role, SortClass, Term, Unfold, Written};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ast, Binder as AstBinder, Branch, CtorDecl, Expr, ExprId, FieldPat};
use lus_syntax::ast::{FunctionData, FunctionId};
use lus_syntax::ast::{Mark as AstMark, NodeId, Pat, PatId, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::fix;
use crate::roles::{self, Callee, Entry};

/// How deep the walk over the text of a signature goes. The parser stops at a
/// nesting of 256, so nothing real reaches this.
const MAX_WALK: u32 = 512;

/// Whether the self name of a function is the top-level definition being
/// elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfAs {
    /// The function is the whole value of the definition, so its self name is
    /// that global.
    Definition,
    /// Anywhere else: the self name makes a `Fix`.
    Local,
}

/// One binder of a signature, as the context holds it.
pub struct SignatureLocal {
    /// Its name as the source wrote it.
    pub sym: Option<Symbol>,
    /// Its name, for printing.
    pub name: Name,
    /// Its type, under the binders before it.
    pub ty: Value,
    /// Its mark.
    pub mark: Mark,
}

/// A function type as elaboration produces it. The binders are in scope when this is
/// given back; the caller drops them with `Ctx::truncate_locals(outer)`.
pub struct FunctionSignature {
    /// The binders, with their marks and their implicit flags.
    pub telescope: TelescopeId,
    /// The result type, under the binders.
    pub result: TermId,
    /// The value of the result type, under the binders.
    pub result_ty: Value,
    /// The function type itself.
    pub pi: TermId,
    /// The level of the function type.
    pub level: LevelId,
    /// How many locals were in scope before the binders.
    pub outer: usize,
    /// The binders as locals, so that a caller can bring them back.
    pub locals: Vec<SignatureLocal>,
}

/// What a walk over the text of a signature looks for.
#[derive(Clone, Copy)]
enum Looking {
    /// A binder of a function or of a constructor: its bare name
    /// (`lang.md` 2.3).
    Bare(Symbol),
    /// A field of a tuple type, which is only ever written through the self
    /// name of the tuple: `out.len` (`lang.md` 2.13).
    Field {
        /// The self name the tuple type gave itself.
        self_name: Symbol,
        /// The field that is looked for after the dot.
        field: Symbol,
    },
}

impl Looking {
    /// The name a binder hides when it takes it: the name itself, or the self
    /// name of the tuple a field goes through.
    fn hidden_by(self) -> Symbol {
        match self {
            Looking::Bare(sym) => sym,
            Looking::Field { self_name, .. } => self_name,
        }
    }
}

/// How a later binder of a signature can mention an earlier one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mentions {
    /// By its bare name: the binders of a function and the fields of a
    /// constructor (`lang.md` 2.3).
    Bare,
    /// Through the self name of a tuple type, as `out.len`. The fields are
    /// never in scope bare, so with no self name nothing can mention a field
    /// at all (`lang.md` 2.13).
    SelfName(Option<Symbol>),
}

/// Which binders of a signature are implicit: the erased ones that a later
/// binder's type or the result mentions, not hidden by another binder of that
/// name (`lang.md` 2.3 and 2.13).
///
/// A caller that knows its result elaborates to a `Sort` clears every flag: a
/// type former has no implicit parameters.
pub fn implicit_binders(
    ast: &Ast,
    binders: &[AstBinder],
    result: Option<ExprId>,
    how: Mentions,
) -> Vec<bool> {
    let mut flags = vec![false; binders.len()];
    // A tuple type with no self name has no way to name a field, so no field
    // of it is implicit.
    if how == Mentions::SelfName(None) {
        return flags;
    }
    for (at, binder) in binders.iter().enumerate() {
        if !erased_head(ast, binder.ty) {
            continue;
        }
        let looking = match how {
            Mentions::SelfName(Some(self_name)) => Looking::Field {
                self_name,
                field: binder.name.sym,
            },
            _ => Looking::Bare(binder.name.sym),
        };
        let mut hidden = false;
        let mut used = false;
        for later in binders.iter().skip(at.saturating_add(1)) {
            // The type of a binder stands before that binder's own name, so a
            // binder of the same name hides the one above it only afterwards.
            if mentions(ast, later.ty, looking, 0) {
                used = true;
                break;
            }
            // A field of a tuple type is no name in scope, so a later field
            // hides nothing; only a bare name can be hidden here.
            if how == Mentions::Bare && later.name.sym == binder.name.sym {
                hidden = true;
                break;
            }
        }
        if !used
            && !hidden
            && let Some(result) = result
        {
            used = mentions(ast, result, looking, 0);
        }
        if let Some(flag) = flags.get_mut(at) {
            *flag = used;
        }
    }
    flags
}

/// Whether the head of a binder's type makes it erased as the text reads:
/// `0 T`, or a sort. Only [`implicit_binders`] reads the text this way.
fn erased_head(ast: &Ast, ty: ExprId) -> bool {
    match *ast.expr(ty) {
        Expr::Type => true,
        Expr::Marked { mark, inner } => {
            mark == AstMark::Zero || matches!(ast.expr(inner), Expr::Type)
        }
        _ => false,
    }
}

/// The type of the first field of a tuple type that names an earlier field
/// by its bare name, if one does.
pub fn mentions_an_earlier_field(ast: &Ast, binders: &[AstBinder]) -> Option<ExprId> {
    for (at, later) in binders.iter().enumerate() {
        for earlier in binders.iter().take(at) {
            if mentions(ast, later.ty, Looking::Bare(earlier.name.sym), 0) {
                return Some(later.ty);
            }
        }
    }
    None
}

/// A function type, or a function with a body.
pub fn infer_function(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
) -> Elab<(TermId, Value)> {
    infer_function_of_class(ctx, expr, id, self_as, PiClass::Computed)
}

/// The same, with the class written before `function`: `0 function` is
/// `PiClass::Zero` (`lang.md` 2.5). `expr` is the whole expression, the mark
/// included, which is what a top-level definition's value is.
pub fn infer_function_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
    written: PiClass,
) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(body) = data.body else {
        let signature = signature_of_class(ctx, expr, id, written)?;
        ctx.truncate_locals(signature.outer);
        return Ok((signature.pi, Value::Sort(signature.level, SortClass::Any)));
    };
    // A function that calls itself, by `self` or by its label, has a self
    // name; one that is not the definition being elaborated makes a `Fix`.
    let recursive = calls_itself(ctx, &data, body);
    if recursive && self_as == SelfAs::Local {
        return fix::infer_fix(ctx, expr, id);
    }
    let origin = ctx.origin_of_expr(expr);
    let signature = signature_of_class(ctx, expr, id, written)?;
    let outer = signature.outer;
    // The type is closed at the top level, and the self name stands before the
    // binders, so they go away while the global is declared.
    ctx.truncate_locals(outer);
    let pi_value = ctx.eval(signature.pi)?;
    // A function with a signature is a function with a declared type
    // (`lang.md` 2.5), and a definition that fails keeps its declared type, so
    // the ones that mention it are still checked (`lang.md` section 8). The
    // global is declared before the body for that, once nothing in the
    // signature waits for the body to be solved.
    if self_as == SelfAs::Definition
        && !recursive
        && has_unsolved_meta(ctx.cx(), signature.pi).is_none()
    {
        let depth = ctx.depth();
        let pi = zonk(ctx.cx_mut(), depth, signature.pi)?;
        self_global(ctx, pi)?;
    }
    if recursive {
        let global = self_global(ctx, signature.pi)?;
        let text = match data.label {
            Some(label) => ctx.name(label.sym),
            None => ctx.no_name(),
        };
        ctx.push_self_function(
            data.label.map(|label| label.sym),
            text,
            pi_value.clone(),
            SelfFunction::Definition(global),
        );
    }
    open_signature(ctx, &signature);
    let result_ty = signature.result_ty.clone();
    let body = check(ctx, body, &result_ty)?;
    ctx.truncate_locals(outer);
    let term = ctx.add(Term::Lam(signature.telescope, body), origin);
    Ok((term, pi_value))
}

/// Elaborates the binders and the result of a `function`, and leaves the
/// binders in scope. Every type is elaborated in an erased position, and each
/// one is a type at a level of its own, at most the level of the whole
/// (`lang.md` 1.4).
pub fn signature(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<FunctionSignature> {
    signature_of_class(ctx, expr, id, PiClass::Computed)
}

/// The same, with the class written before `function`. The roles of the
/// binders follow the class of the function type (`lang.md` 2.3 and 2.5).
pub fn signature_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    written: PiClass,
) -> Elab<FunctionSignature> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let list = ctx.binders(data.params);
    let outer = ctx.locals_len();
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let made = binders_and_result(ctx, expr, &list, data.result, level, written);
    ctx.set_position(was);
    let (mut binders, entries, locals, result, result_ty, class) = made?;
    let callee = match class {
        PiClass::Zero => Callee::Erased,
        PiClass::Runs => Callee::Runtime,
        PiClass::Computed => Callee::of_class(roles::class_here(ctx, &result_ty)?),
    };
    let found = roles::findable(ctx, &binders, &[result]);
    roles::assign(ctx, callee, &mut binders, &entries, &found)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let pi = ctx.add(Term::Pi(telescope, result, class), origin);
    Ok(FunctionSignature {
        telescope,
        result,
        result_ty,
        pi,
        level,
        outer,
        locals,
    })
}

/// What [`binders_and_result`] gives: the binders, what their roles are read
/// from, the binders as locals, the result and its value, and the class of
/// the function type.
type Signed = (
    Vec<Binder>,
    Vec<Entry>,
    Vec<SignatureLocal>,
    TermId,
    Value,
    PiClass,
);

/// The binders of a signature, each pushed as it is read, and the result.
fn binders_and_result(
    ctx: &mut Ctx,
    expr: ExprId,
    list: &[AstBinder],
    written_result: Option<ExprId>,
    level: LevelId,
    written: PiClass,
) -> Elab<Signed> {
    let origin = ctx.origin_of_expr(expr);
    let mut binders = Vec::with_capacity(list.len());
    let mut entries = Vec::with_capacity(list.len());
    let mut locals = Vec::with_capacity(list.len());
    let mut writes = false;
    for binder in list {
        let made = elab_binder(ctx, binder, Some(level))?;
        writes = writes || made.writes;
        let name = made.binder.name;
        let mark = made.mark();
        ctx.push_bound(Some(binder.name.sym), name, made.value.clone(), Some(mark));
        locals.push(SignatureLocal {
            sym: Some(binder.name.sym),
            name,
            ty: made.value.clone(),
            mark,
        });
        binders.push(made.binder);
        entries.push(made.entry);
    }
    let of_result = ctx.fresh_level();
    let result = match written_result {
        Some(written) => check(ctx, written, &Value::Sort(of_result, SortClass::Any))?,
        // A function with no `->` has no value: its result is `Unit`
        // (`lang.md` 2.5).
        None => unit_type(ctx, expr)?,
    };
    ctx.level_le(of_result, level, origin)?;
    let result_ty = ctx.eval(result)?;
    // A function type with a `mut` parameter writes, so it runs even when
    // its result is a fact about what it wrote (`lang.md` 2.5).
    let class = match written {
        PiClass::Computed if writes => PiClass::Runs,
        other => other,
    };
    Ok((binders, entries, locals, result, result_ty, class))
}

/// Brings the binders of a signature back into scope, as they were.
pub fn open_signature(ctx: &mut Ctx, signature: &FunctionSignature) {
    for local in &signature.locals {
        ctx.push_bound(local.sym, local.name, local.ty.clone(), Some(local.mark));
    }
}

// ---- the prefixes of a binder's type ----------------------------------------

/// What the prefixes at the head of a binder's type say, in the order they
/// stand: a mark, `ref` or `mut`, `const` (`lang.md` 2.1 and 4.6).
#[derive(Clone, Copy, Debug)]
pub struct Prefix {
    /// The mark and the expression it heads, when one is written. A mark
    /// before `Type`, `type`, `function` or a tuple type with `0` is part of
    /// that type and no mark of the binder.
    pub mark: Option<(AstMark, ExprId)>,
    /// `ref` or `mut`, with the expression it heads. True for `mut`.
    pub lend: Option<(bool, ExprId)>,
    /// `const`, which makes the binder a key, with the expression it heads.
    pub key: Option<ExprId>,
    /// The type to elaborate.
    pub ty: ExprId,
}

/// Reads the prefixes at the head of a binder's type. The parser keeps them
/// in order, each at most once (`lang.md` 2.1).
pub fn read_prefix(ast: &Ast, ty: ExprId) -> Prefix {
    let mut prefix = Prefix {
        mark: None,
        lend: None,
        key: None,
        ty,
    };
    if let Expr::Marked { mark, inner } = *ast.expr(ty)
        && !is_class_form(ast, mark, inner)
    {
        prefix.mark = Some((mark, ty));
        prefix.ty = inner;
    }
    match *ast.expr(prefix.ty) {
        // A lend is elaborated whole: its prefixes are the lend's.
        Expr::Ref(_) => prefix.lend = Some((false, prefix.ty)),
        Expr::Mut { .. } => prefix.lend = Some((true, prefix.ty)),
        Expr::Const(inner) => {
            prefix.key = Some(prefix.ty);
            prefix.ty = inner;
        }
        _ => {}
    }
    prefix
}

/// Whether a mark stands on a form whose class it declares: `c Type`,
/// `c type`, `c function` and `0 (a: T, ...)` (`lang.md` 4.6).
pub fn is_class_form(ast: &Ast, mark: AstMark, inner: ExprId) -> bool {
    match ast.expr(inner) {
        Expr::Type | Expr::TypeDef(_) | Expr::Function(_) => true,
        Expr::TupleType(_) => mark == AstMark::Zero,
        _ => false,
    }
}

/// One binder elaborated: the core binder, with no role yet, and what its
/// role is read from.
pub struct MadeBinder {
    /// The binder. Its role is given once the class of the callee is known.
    pub binder: Binder,
    /// Its type, as a value.
    pub value: Value,
    /// What its role is read from.
    pub entry: Entry,
    /// True when its type is a `mut` lend: the function writes, so it runs.
    pub writes: bool,
}

impl MadeBinder {
    /// The mark the context keeps for the binder: the class it counts at.
    pub fn mark(&self) -> Mark {
        match self.entry.class {
            Class4::Zero => Mark::Erased,
            Class4::Many => Mark::Many,
            Class4::One | Class4::Unknown => Mark::One,
        }
    }
}

/// Elaborates one binder of a signature, a constructor, a `type` or a tuple
/// type: its prefixes, its type, its default. The binders before it are in
/// scope and it is not pushed. `within` is the level of the whole, which the
/// binder's type is at most.
pub fn elab_binder(
    ctx: &mut Ctx,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<MadeBinder> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let prefix = read_prefix(ast, written.ty);
    before_the_type(ctx, &prefix)?;
    let here = ctx.origin_of_expr(written.ty);
    let of_binder = ctx.fresh_level();
    let ty = check(ctx, prefix.ty, &Value::Sort(of_binder, SortClass::Any))?;
    if let Some(level) = within {
        ctx.level_le(of_binder, level, here)?;
    }
    let value = ctx.eval(ty)?;
    let class = roles::class_here(ctx, &value)?;
    let written_mark = mark_on(ctx, &prefix, &value, class)?;
    if let Some(key) = prefix.key
        && holds_a_cell(ctx, &value, 0, &mut Vec::new())?
    {
        return Err(prefix_error(
            ctx,
            key,
            &value,
            class,
            "a cell is allocated, never known",
        ));
    }
    let (default, default_at) = match written.default {
        Some(default) => (
            Some(elab_default(ctx, default, &value)?),
            Some(ctx.expr_loc(default)),
        ),
        None => (None, None),
    };
    let name = ctx.name(written.name.sym);
    let binder = Binder {
        name,
        ty,
        written: written_mark,
        implicit: false,
        role: Role::Positional,
        key: prefix.key.is_some(),
        default,
        twin_of: None,
    };
    Ok(MadeBinder {
        binder,
        value: value.clone(),
        entry: Entry {
            class: roles::effective(written_mark, class),
            default_at,
            ty: value,
        },
        writes: matches!(prefix.lend, Some((true, _))),
    })
}

/// The errors of the prefixes that the type itself has no part in
/// (`lang.md` 4.6): a mark on a lend, a mark on a key, `mut const`.
fn before_the_type(ctx: &mut Ctx, prefix: &Prefix) -> Elab<()> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    if let Some((true, lend)) = prefix.lend
        && let Expr::Mut { inner, .. } = *ast.expr(lend)
        && let Expr::Const(_) = ast.expr(inner)
    {
        return Err(plain_prefix_error(
            ctx,
            lend,
            "`mut const` writes nothing computed: write `ref const e`",
        ));
    }
    let Some((mark, at)) = prefix.mark else {
        return Ok(());
    };
    if prefix.lend.is_some() {
        let why = match mark {
            AstMark::Zero => return Ok(()),
            AstMark::One => "a lend is used once already: the `1` says nothing",
            AstMark::Many => "a lend is `*` by itself or cannot be",
        };
        return Err(plain_prefix_error(ctx, at, why));
    }
    if prefix.key.is_some() && mark == AstMark::Zero {
        return Err(plain_prefix_error(
            ctx,
            at,
            "a key is erased at the call already: the `0` says nothing",
        ));
    }
    Ok(())
}

/// What the mark at the head of a binder's type writes, once the class of
/// the type is known (`lang.md` 1.2 and 4.6): `0` fits every type, `1` fits a
/// type of class `*`, and `*` fits no type but `Type` and `type`.
fn mark_on(ctx: &mut Ctx, prefix: &Prefix, ty: &Value, class: Class4) -> Elab<Written> {
    let Some((mark, at)) = prefix.mark else {
        return Ok(Written::None);
    };
    match mark {
        AstMark::Zero => Ok(Written::Ghost),
        AstMark::One => match class {
            // A type whose class is not known counts as `1`, and at an
            // instance of class `*` the mark consumes it once.
            Class4::Many | Class4::Unknown => Ok(Written::Once),
            Class4::One => Err(prefix_error(ctx, at, ty, class, "the `1` says nothing")),
            Class4::Zero => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "an erased value is never used once",
            )),
        },
        AstMark::Many => {
            let why = if class == Class4::Many {
                "the `*` says nothing"
            } else {
                "a type is `*` by itself or cannot be"
            };
            Err(prefix_error(ctx, at, ty, class, why))
        }
    }
}

/// LUS2018 on a prefix and the type it stands on, with the class of that
/// type (`lang.md` 4.6).
fn prefix_error(ctx: &mut Ctx, at: ExprId, ty: &Value, class: Class4, why: &str) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.expr_loc(at);
    let class = roles::class_text(class);
    ElabError::of(
        Diagnostic::new(
            codes::PREFIX_DOES_NOT_FIT,
            loc,
            format!("this prefix does not fit `{text}`, of class `{class}`: {why}"),
        )
        .with_data("type", Data::str(text))
        .with_data("class", Data::str(class)),
    )
}

/// LUS2018 on a prefix whatever the type: the reason says it all.
pub fn plain_prefix_error(ctx: &Ctx, at: ExprId, why: &str) -> ElabError {
    let loc = ctx.expr_loc(at);
    ElabError::of(
        Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, loc, why.to_string())
            .with_data("reason", Data::str(why)),
    )
}

/// Whether a type is a `Ptr` or holds one in a field, through its
/// constructors and its tuple fields (`lang.md` 2.15): a cell is allocated,
/// so no key names one.
fn holds_a_cell(ctx: &mut Ctx, ty: &Value, rec: u32, seen: &mut Vec<TypeConId>) -> Elab<bool> {
    if rec >= MAX_WALK {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let ptr = ctx.cx().signature().builtins().ptr;
    match ctx.force(ty)? {
        Value::Rigid(Head::Global(global), _) => Ok(Some(global) == ptr),
        Value::TupleTy(closure, _) => {
            let (_, types) = roles::open(ctx, &closure.env, closure.telescope, &[])?;
            for field in &types {
                if holds_a_cell(ctx, field, next, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::TypeCon(type_con, args) => {
            if seen.contains(&type_con) {
                return Ok(false);
            }
            seen.push(type_con);
            let Some(decl) = ctx.cx().signature().type_con(type_con) else {
                return Ok(false);
            };
            let count = ctx.cx().store().telescope_len(decl.params) as usize;
            let env = Env::empty().extend(args.iter().take(count).cloned());
            for ctor in decl.ctors.clone() {
                let Some(fields) = ctx.cx().signature().ctor(ctor).map(|found| found.fields) else {
                    continue;
                };
                let (_, types) = roles::open(ctx, &env, fields, &[])?;
                for field in &types {
                    if holds_a_cell(ctx, field, next, seen)? {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// A default, elaborated under the binders before it (`lang.md` 2.3). Its
/// type is inferred and not checked against the binder's: the binder's type
/// may mention binders a call gives, and each call checks the default at its
/// own instance. A form that takes its type from where it stands is checked
/// against the binder's type, which is the only type there is for it; and an
/// inferred type that an unknown still leaves open meets the binder's type,
/// which is what fixes it.
fn elab_default(ctx: &mut Ctx, default: ExprId, ty: &Value) -> Elab<TermId> {
    if takes_its_type(ctx, default) {
        return check(ctx, default, ty);
    }
    let (term, found) = crate::expr::infer(ctx, default)?;
    let quoted = ctx.quote(&found)?;
    if has_unsolved_meta(ctx.cx(), quoted).is_some() {
        let origin = ctx.origin_of_expr(default);
        ctx.unify(origin, &found, ty)?;
    }
    Ok(term)
}

/// Whether an expression has no type of its own (`lang.md` 2.3).
fn takes_its_type(ctx: &Ctx, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_) | Expr::Lambda { .. } | Expr::Tuple(_) | Expr::Ctor(_) => true,
        Expr::Call { head, .. } => matches!(ctx.expr(head), Expr::Ctor(_)),
        _ => false,
    }
}

/// The `Unit` of the prelude, the result of a function with no value
/// (`lang.md` 2.1).
pub fn unit_type(ctx: &mut Ctx, expr: ExprId) -> Elab<TermId> {
    let Some(unit) = ctx.cx().signature().builtins().unit else {
        let loc = ctx.expr_loc(expr);
        return Err(ElabError::not_implemented(
            loc,
            "a function with no value where the prelude has no `Unit`",
            "E1b",
        ));
    };
    let origin = ctx.origin_of_expr(expr);
    Ok(ctx.add(Term::TypeCon(unit), origin))
}

/// Whether a function calls itself: it has a label, or its body writes
/// `self` outside any function or `loop` of its own (`lang.md` 2.1).
pub fn calls_itself(ctx: &Ctx, data: &FunctionData, body: ExprId) -> bool {
    data.label.is_some() || ctx.ast().is_some_and(|ast| mentions_self(ast, body, 0))
}

/// Whether `self` stands in an expression and means the function around it:
/// a nested function with a body, and the body of a `loop`, bind a `self` of
/// their own. The first values of a loop's state stand outside the loop.
pub fn mentions_self(ast: &Ast, expr: ExprId, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let next = depth.saturating_add(1);
    match *ast.expr(expr) {
        Expr::SelfFn => true,
        Expr::Function(id) if ast.function(id).is_some_and(|data| data.body.is_some()) => false,
        Expr::Loop(id) => ast.loop_data(id).is_some_and(|data| {
            ast.loop_states(data.states).iter().any(|state| {
                state
                    .start
                    .is_some_and(|start| mentions_self(ast, start, next))
            })
        }),
        _ => ast
            .children(NodeId::Expr(expr))
            .any(|child| node_mentions_self(ast, child, next)),
    }
}

/// The same walk on a node that may be no expression: a statement, a
/// pattern, an argument, a branch.
fn node_mentions_self(ast: &Ast, node: NodeId, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    match node {
        NodeId::Expr(expr) => mentions_self(ast, expr, depth),
        _ => ast
            .children(node)
            .any(|child| node_mentions_self(ast, child, depth.saturating_add(1))),
    }
}

/// The global the self name of a top-level definition stands for. A definition
/// with a declared type has one already; one with none takes the function's
/// own type.
fn self_global(ctx: &mut Ctx, pi: TermId) -> Elab<GlobalId> {
    let Some(definition) = ctx.definition().copied() else {
        // A self name outside a definition cannot happen: `top.rs` is the only
        // caller that asks for `SelfAs::Definition`.
        return Err(ElabError::Core(CoreError::BadId));
    };
    if let Some(global) = definition.global {
        return Ok(global);
    }
    let global = ctx.declare_global(
        Some(definition.item),
        GlobalDecl {
            name: definition.name,
            ty: pi,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
    ctx.set_definition_global(global);
    Ok(global)
}

// ---- the text of a signature ------------------------------------------------

/// Whether what is looked for occurs in the text of an expression, with
/// every binding form of the language hiding it inside its own scope.
fn mentions(ast: &Ast, expr: ExprId, looking: Looking, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let next = depth.saturating_add(1);
    let sym = looking.hidden_by();
    match *ast.expr(expr) {
        // A bare name is a field of no tuple type (`lang.md` 2.13).
        Expr::Name(name) => matches!(looking, Looking::Bare(_)) && name.sym == sym,
        Expr::Path { base, field } => {
            if let Looking::Field {
                self_name,
                field: wanted,
            } = looking
                && field.sym == wanted
                && let Expr::Name(head) = *ast.expr(base)
                && head.sym == self_name
            {
                return true;
            }
            mentions(ast, base, looking, next)
        }
        Expr::Marked { inner, .. } | Expr::Ref(inner) | Expr::Const(inner) => {
            mentions(ast, inner, looking, next)
        }
        Expr::Mut { inner, to } => {
            mentions(ast, inner, looking, next)
                || to.is_some_and(|to| mentions(ast, to, looking, next))
        }
        Expr::Index { base, index } => {
            mentions(ast, base, looking, next) || mentions(ast, index, looking, next)
        }
        Expr::Call { head, args } => {
            mentions(ast, head, looking, next)
                || ast
                    .args(args)
                    .iter()
                    .any(|arg| mentions(ast, arg.value, looking, next))
        }
        Expr::Tuple(elems) => ast
            .args(elems)
            .iter()
            .any(|arg| mentions(ast, arg.value, looking, next)),
        Expr::List(elems) => ast
            .expr_list(elems)
            .iter()
            .any(|elem| mentions(ast, *elem, looking, next)),
        Expr::Repeat { value, count } => {
            mentions(ast, value, looking, next) || mentions(ast, count, looking, next)
        }
        Expr::Binary { lhs, rhs, .. } => {
            mentions(ast, lhs, looking, next) || mentions(ast, rhs, looking, next)
        }
        Expr::Block { stmts, tail } => match statements(ast, ast.stmt_list(stmts), looking, next) {
            Scan::Found => true,
            Scan::Hidden => false,
            Scan::Nothing => tail.is_some_and(|tail| mentions(ast, tail, looking, next)),
        },
        Expr::Lambda { params, body } => {
            !binds_field_pats(ast, params, sym) && mentions(ast, body, looking, next)
        }
        Expr::Match {
            scrutinee,
            branches,
        } => {
            mentions(ast, scrutinee, looking, next)
                || ast
                    .branches(branches)
                    .iter()
                    .any(|branch| branch_mentions(ast, branch, looking, next))
        }
        Expr::Function(id) => {
            let Some(data) = ast.function(id) else {
                return false;
            };
            if data.label.map(|name| name.sym) == Some(sym) {
                return false;
            }
            match binders_mention(ast, ast.binders(data.params), looking, next) {
                Scan::Found => return true,
                Scan::Hidden => return false,
                Scan::Nothing => {}
            }
            data.result
                .is_some_and(|result| mentions(ast, result, looking, next))
                || data
                    .body
                    .is_some_and(|body| mentions(ast, body, looking, next))
        }
        Expr::TupleType(binders) => {
            binders_mention(ast, ast.binders(binders), looking, next) == Scan::Found
        }
        Expr::TypeDef(id) => {
            let Some(data) = ast.type_def(id) else {
                return false;
            };
            if data.label.map(|name| name.sym) == Some(sym) {
                return false;
            }
            match binders_mention(ast, ast.binders(data.params), looking, next) {
                Scan::Found => return true,
                Scan::Hidden => return false,
                Scan::Nothing => {}
            }
            ast.ctors(data.ctors)
                .iter()
                .any(|ctor| ctor_mentions(ast, ctor, looking, next))
        }
        Expr::Loop(id) => {
            let Some(data) = ast.loop_data(id) else {
                return false;
            };
            let mut hidden = data.label.map(|name| name.sym) == Some(sym);
            for state in ast.loop_states(data.states) {
                if !hidden
                    && (state.ty.is_some_and(|ty| mentions(ast, ty, looking, next))
                        || state
                            .start
                            .is_some_and(|start| mentions(ast, start, looking, next)))
                {
                    return true;
                }
                if state.name.sym == sym {
                    hidden = true;
                }
            }
            !hidden && mentions(ast, data.body, looking, next)
        }
        Expr::Error
        | Expr::Type
        | Expr::SelfFn
        | Expr::SelfType
        | Expr::Hole
        | Expr::Ctor(_)
        | Expr::Number(_)
        | Expr::Str(_) => false,
    }
}

/// What a walk over a list of binders or statements found: the name, a
/// binder that hides it from there on, or neither.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scan {
    /// The name occurs.
    Found,
    /// A binder of the same name hides it from what follows.
    Hidden,
    /// Neither.
    Nothing,
}

/// The binders of a signature, left to right: the type and the default of a
/// binder stand before its own name, which hides the one looked for from
/// there on.
fn binders_mention(ast: &Ast, binders: &[AstBinder], looking: Looking, depth: u32) -> Scan {
    let sym = looking.hidden_by();
    for binder in binders {
        if mentions(ast, binder.ty, looking, depth)
            || binder
                .default
                .is_some_and(|default| mentions(ast, default, looking, depth))
        {
            return Scan::Found;
        }
        if binder.name.sym == sym {
            return Scan::Hidden;
        }
    }
    Scan::Nothing
}

/// The statements of a block, where a binding hides the name from there on.
fn statements(ast: &Ast, stmts: &[StmtId], looking: Looking, depth: u32) -> Scan {
    let sym = looking.hidden_by();
    for stmt in stmts {
        match *ast.stmt(*stmt) {
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => {
                if ty.is_some_and(|ty| mentions(ast, ty, looking, depth))
                    || mentions(ast, value, looking, depth)
                {
                    return Scan::Found;
                }
                if let Some(branches) = exits
                    && ast
                        .branches(branches)
                        .iter()
                        .any(|branch| branch_mentions(ast, branch, looking, depth))
                {
                    return Scan::Found;
                }
                if binds(ast, pat, sym) {
                    return Scan::Hidden;
                }
            }
            Stmt::Expr(value) if mentions(ast, value, looking, depth) => return Scan::Found,
            _ => {}
        }
    }
    Scan::Nothing
}

/// One branch: its pattern hides the names it binds from its body.
fn branch_mentions(ast: &Ast, branch: &Branch, looking: Looking, depth: u32) -> bool {
    !binds(ast, branch.pat, looking.hidden_by()) && mentions(ast, branch.body, looking, depth)
}

/// One constructor of a `type`: its fields and its result.
fn ctor_mentions(ast: &Ast, ctor: &CtorDecl, looking: Looking, depth: u32) -> bool {
    match binders_mention(ast, ast.binders(ctor.fields), looking, depth) {
        Scan::Found => true,
        Scan::Hidden => false,
        Scan::Nothing => ctor.ty.is_some_and(|ty| mentions(ast, ty, looking, depth)),
    }
}

/// Whether a pattern binds the name.
fn binds(ast: &Ast, pat: PatId, sym: Symbol) -> bool {
    match *ast.pat(pat) {
        Pat::Name(name) => name.sym == sym,
        Pat::Ctor { fields, .. } => binds_field_pats(ast, fields, sym),
        Pat::Tuple(fields) => binds_field_pats(ast, fields, sym),
        Pat::As { pat, name } => name.sym == sym || binds(ast, pat, sym),
        // A path rebinds a field of its base and binds no new name.
        Pat::Path { .. } | Pat::Wildcard | Pat::Error => false,
    }
}

/// Whether any field of a pattern, or any parameter of a lambda, binds the
/// name.
fn binds_field_pats(ast: &Ast, fields: Range<FieldPat>, sym: Symbol) -> bool {
    ast.field_pats(fields)
        .iter()
        .any(|field| binds(ast, field.pat, sym))
}
