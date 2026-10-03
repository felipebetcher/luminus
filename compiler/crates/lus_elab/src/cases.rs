//! An address that is a `match` (`lang.md` 4.6): a request whose address is
//! stuck on a scrutinee, or that an equation in scope ties to an address
//! stuck on one, is answered under each constructor of the scrutinee.
//!
//! Under each case the scrutinee is that constructor of fresh fields, as in
//! a branch the program writes, and the search runs there: the token whose
//! address is the one asked, by conversion or by 3.2 and 3.1. A case whose
//! answer is still stuck is split again, up to eight scrutinees in all
//! (LUS9006 past them). The tokens found make one set, and the checker
//! binds them in front of the statement:
//!
//! ```text
//! (found, rest) = match s { .Yes { (right, left) } .No { (left, right) } };
//! ```
//!
//! Each branch gives every token of the set once, the one found first, so
//! the branches leave the same tokens (section 2.6). The type of each field
//! is the type every case gives it: one type where they agree, and where
//! they differ the head they share with a `match` on the scrutinee at each
//! argument that differs, as the branches of a `match` the program writes
//! leave a token. So the address, the content and the part of a token that
//! differ by case are such a `match`, which 3.1 reads as an atom. The token
//! found is at the `match` of the addresses each case found, and the request
//! asked again under the binding finds it there, by conversion or by 3.2.
//!
//! The search under the cases runs where the request is asked, and the move
//! names what it found by paths and levels only: the statement is undone
//! before the binding is written, and what it made is gone.
//!
//! The scrutinee is a local that nothing defined: a branch defines it as
//! its constructor, so what is written over it reduces there, in the core
//! as here (section 2.6).

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Binder, BranchData, MatchData, Term, Written};
use lus_core::value::{Elim, Env, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::matching::{CheckerBranch, checker_branch};
use crate::memory::{Rest, Same, same_address, with_tuple};
use crate::moves::{Kind, Move, Token};

/// The most scrutinees one request is split on (`lang.md` 4.6).
pub const MAX_SCRUTINEES: usize = 8;

/// What a message calls the binding that takes the tokens apart by case.
pub const CASE: &str = "the split by case";

/// How deep the reading of a value looks for a scrutinee, and how deep two
/// values are joined argument by argument.
const MAX_READ: u32 = 16;

/// What the search under the cases found: where it split, and the token of
/// each case. It names locals by level and tokens by path.
pub struct Plan {
    node: Node,
    /// The tokens of the set, in the order the cases first find them.
    pub tokens: Vec<Token>,
    /// The address asked, where it names nothing the statement made: a
    /// token that a case found at it by a proof is cast to it.
    at: Option<Value>,
    /// Where the address stands among the arguments of the token.
    place: usize,
    /// The type of the address, as a token in scope has it.
    ty: Value,
}

/// How far the cases go: the token a case found, by its place in the set,
/// or a split on a scrutinee.
enum Node {
    Leaf(Leaf),
    Split(Split),
}

/// The token a case found.
#[derive(Clone, Copy)]
struct Leaf {
    /// Its place among the tokens in scope, then in the set.
    found: usize,
    /// Whether it is at the address asked by a proof, and not as it is.
    cast: bool,
}

/// A split on one scrutinee.
struct Split {
    /// The local split on.
    level: Lvl,
    /// Each constructor that index unification lets through, and what is
    /// found under it.
    cases: Vec<(CtorId, Node)>,
}

/// A token in scope that may answer.
struct Held {
    root: Lvl,
    steps: Vec<(u32, Name)>,
    ty: Value,
}

/// What a request asks, as the search under the cases reads it.
struct Asked {
    /// The former of the token asked.
    former: GlobalId,
    /// Where its address stands among its arguments.
    place: usize,
    /// The address asked.
    at: Value,
    /// Its type, a `Ref`.
    ty: Value,
    /// Where the request stands.
    origin: Origin,
}

/// Why the search under the cases stopped.
enum Stop {
    /// A case found no token at the address, or several.
    Nothing,
    /// More than eight scrutinees.
    TooMany,
}

/// The local a stuck `match` waits on, when the search splits on it: a
/// variable that nothing defined (`lang.md` 4.6).
pub fn splits_on(ctx: &Ctx, scrutinee: &Value) -> Elab<Option<Lvl>> {
    Ok(match ctx.force(scrutinee)? {
        Value::Rigid(Head::Var(level), spine)
            if spine.is_empty() && ctx.cx().def(level).is_none() =>
        {
            Some(level)
        }
        _ => None,
    })
}

/// The move that answers a request of type `asked` whose address
/// `question` could not decide, where the search under the cases does
/// (`lang.md` 4.6). `question` is `Eq(ty, held, at)`, of the address of a
/// candidate and the address asked. More than eight scrutinees is LUS9006.
pub fn by_case(
    ctx: &mut Ctx,
    asked: &Value,
    question: &Value,
    made: (Origin, &str),
) -> Elab<Option<Kind>> {
    let Value::TypeCon(_, sides) = ctx.force(question)? else {
        return Ok(None);
    };
    let [ty, _, at] = sides.as_ref() else {
        return Ok(None);
    };
    let Some((former, args)) = former_of(ctx, asked)? else {
        return Ok(None);
    };
    let mut place = None;
    for (number, arg) in args.iter().enumerate() {
        if crate::call::converts_as_is(ctx, arg, at)? {
            place = Some(number);
            break;
        }
    }
    let Some(place) = place else {
        return Ok(None);
    };
    let wanted = Asked {
        former,
        place,
        at: at.clone(),
        ty: ty.clone(),
        origin: made.0,
    };
    let held = held(ctx, &wanted)?;
    if held.is_empty() || scrutinee(ctx, &wanted, &held)?.is_none() {
        return Ok(None);
    }
    // The search asks goals and makes terms that nothing keeps.
    let checkpoint = ctx.checkpoint();
    let mut count = 0;
    let planned = plan(ctx, &wanted, &held, &mut count, true);
    ctx.rewind(checkpoint);
    let node = match planned? {
        Ok(node) => node,
        Err(Stop::TooMany) => return Err(too_many(ctx, made)),
        Err(Stop::Nothing) => return Ok(None),
    };
    // The set, and each leaf by its place in it.
    let mut order = Vec::new();
    let node = renumber(node, &mut order);
    // One token that every case finds as it is would come back as it was.
    if order.len() < 2 && !casts(&node) {
        return Ok(None);
    }
    // A token found by a proof is cast to the address asked, which the
    // binding names: it has to stand where the binding does.
    let at = stable(&wanted.at, 0).then(|| wanted.at.clone());
    if at.is_none() && casts(&node) {
        return Ok(None);
    }
    let Some(first) = held.first() else {
        return Ok(None);
    };
    let Some(ty) = crate::equal_types::argument_type(ctx, &first.ty, place)? else {
        return Ok(None);
    };
    let mut tokens = Vec::with_capacity(order.len());
    for at in order {
        let Some(one) = held.get(at) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        tokens.push(Token {
            root: one.root,
            steps: one.steps.clone(),
        });
    }
    Ok(Some(Kind::Case {
        plan: std::rc::Rc::new(Plan {
            node,
            tokens,
            at,
            place,
            ty,
        }),
    }))
}

/// Whether a case found its token by a proof.
fn casts(node: &Node) -> bool {
    match node {
        Node::Leaf(leaf) => leaf.cast,
        Node::Split(split) => split.cases.iter().any(|(_, under)| casts(under)),
    }
}

/// Whether a value names nothing but locals, globals, constructors,
/// literals and forms over them: nothing the store holds for the statement
/// that made it, which is undone before the binding is written.
fn stable(value: &Value, rec: u32) -> bool {
    if rec >= MAX_READ {
        return false;
    }
    let next = rec.saturating_add(1);
    let all = |values: &[Value]| values.iter().all(|value| stable(value, next));
    let spine_stable = |spine: &[Elim]| {
        spine.iter().all(|elim| match elim {
            Elim::App(args) => all(args),
            Elim::Proj(..) => true,
            Elim::Match(..) => false,
        })
    };
    match value {
        Value::Rigid(Head::Var(_) | Head::Global(_), spine) => spine_stable(spine),
        Value::Rigid(Head::Form(form), spine) => all(&form.values()) && spine_stable(spine),
        Value::Unfold(lus_core::value::UnfoldHead::Global(_), spine, _) => spine_stable(spine),
        Value::Ctor(_, args) | Value::TypeCon(_, args) => all(args),
        Value::Nat(_) | Value::U64(_) | Value::Integer(..) | Value::Str(_) | Value::Sort(..) => {
            true
        }
        _ => false,
    }
}

/// The same node with each leaf numbered by its place in the set, which
/// `order` collects in the order the cases first find each token.
fn renumber(node: Node, order: &mut Vec<usize>) -> Node {
    match node {
        Node::Leaf(leaf) => {
            let place = match order.iter().position(|one| *one == leaf.found) {
                Some(place) => place,
                None => {
                    order.push(leaf.found);
                    order.len().saturating_sub(1)
                }
            };
            Node::Leaf(Leaf {
                found: place,
                cast: leaf.cast,
            })
        }
        Node::Split(split) => Node::Split(Split {
            level: split.level,
            cases: split
                .cases
                .into_iter()
                .map(|(ctor, under)| (ctor, renumber(under, order)))
                .collect(),
        }),
    }
}

/// The former of a token type and its arguments.
fn former_of(ctx: &Ctx, ty: &Value) -> Elab<Option<(GlobalId, Vec<Value>)>> {
    Ok(match ctx.force(ty)? {
        Value::Rigid(Head::Global(id), spine) => match spine.as_slice() {
            [Elim::App(args)] => Some((id, args.to_vec())),
            _ => None,
        },
        _ => None,
    })
}

/// The tokens in scope of the former asked, whose address is of the type
/// asked.
fn held(ctx: &mut Ctx, asked: &Asked) -> Elab<Vec<Held>> {
    let mut out = Vec::new();
    for one in crate::tokens::unspent(ctx)? {
        let Some((former, _)) = former_of(ctx, &one.ty)? else {
            continue;
        };
        if former != asked.former {
            continue;
        }
        let Some(ty) = crate::equal_types::argument_type(ctx, &one.ty, asked.place)? else {
            continue;
        };
        if !crate::call::converts_as_is(ctx, &ty, &asked.ty)? {
            continue;
        }
        out.push(Held {
            root: one.root,
            steps: one.steps,
            ty: one.ty,
        });
    }
    Ok(out)
}

/// The address of a token of the former asked.
fn address(ctx: &Ctx, asked: &Asked, ty: &Value) -> Elab<Option<Value>> {
    Ok(former_of(ctx, ty)?.and_then(|(_, args)| args.get(asked.place).cloned()))
}

/// The local to split on where the search stands: one the address asked
/// is stuck on, then one an address an equation ties it to is stuck on,
/// then the same for the address of each token in scope.
fn scrutinee(ctx: &mut Ctx, asked: &Asked, held: &[Held]) -> Elab<Option<Lvl>> {
    let mut addresses = vec![asked.at.clone()];
    for one in held {
        if let Some(at) = address(ctx, asked, &one.ty)? {
            addresses.push(at);
        }
    }
    for at in &addresses {
        if let Some(level) = stuck_on(ctx, at, 0)? {
            return Ok(Some(level));
        }
        for other in tied_to(ctx, asked, at)? {
            if let Some(level) = stuck_on(ctx, &other, 0)? {
                return Ok(Some(level));
            }
        }
    }
    Ok(None)
}

/// The first local a `match` inside a value waits on that the search
/// splits on, the innermost first.
fn stuck_on(ctx: &mut Ctx, value: &Value, rec: u32) -> Elab<Option<Lvl>> {
    if rec >= MAX_READ {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let args: Vec<Value> = match ctx.force(value)? {
        Value::Rigid(head, spine) => {
            for (number, elim) in spine.iter().enumerate() {
                if let Elim::Match(..) = elim {
                    let before = spine.get(..number).unwrap_or_default().to_vec();
                    let scrutinee = Value::Rigid(head.clone(), before);
                    if let Some(level) = splits_on(ctx, &scrutinee)? {
                        return Ok(Some(level));
                    }
                    if let Some(level) = stuck_on(ctx, &scrutinee, next)? {
                        return Ok(Some(level));
                    }
                }
            }
            spine
                .iter()
                .flat_map(|elim| match elim {
                    Elim::App(args) => args.to_vec(),
                    _ => Vec::new(),
                })
                .collect()
        }
        Value::TypeCon(_, args) | Value::Ctor(_, args) => args.to_vec(),
        _ => Vec::new(),
    };
    for arg in &args {
        if let Some(level) = stuck_on(ctx, arg, next)? {
            return Ok(Some(level));
        }
    }
    Ok(None)
}

/// The other side of each equation in scope, at the type of the address,
/// whose one side is `at`.
fn tied_to(ctx: &mut Ctx, asked: &Asked, at: &Value) -> Elab<Vec<Value>> {
    let Some(eq) = ctx.cx().signature().builtins().eq else {
        return Ok(Vec::new());
    };
    let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty.clone()).collect();
    let mut out = Vec::new();
    for ty in types {
        let Value::TypeCon(id, args) = ctx.force(&ty)? else {
            continue;
        };
        let [of, left, right] = args.as_ref() else {
            continue;
        };
        if id != eq || !crate::call::converts_as_is(ctx, of, &asked.ty)? {
            continue;
        }
        if crate::call::converts_as_is(ctx, left, at)? {
            out.push(right.clone());
        } else if crate::call::converts_as_is(ctx, right, at)? {
            out.push(left.clone());
        }
    }
    Ok(out)
}

/// Finds under each case the token at the address asked, by its place in
/// `held`. `top` is the scope of the request, where no token is proved
/// there.
fn plan(
    ctx: &mut Ctx,
    asked: &Asked,
    held: &[Held],
    count: &mut usize,
    top: bool,
) -> Elab<Result<Node, Stop>> {
    if !top {
        let mut same = Vec::new();
        for (number, one) in held.iter().enumerate() {
            if let Some(at) = address(ctx, asked, &one.ty)?
                && crate::call::converts_as_is(ctx, &at, &asked.at)?
            {
                same.push(number);
            }
        }
        let mut cast = false;
        if same.is_empty() {
            cast = true;
            for (number, one) in held.iter().enumerate() {
                let Some(at) = address(ctx, asked, &one.ty)? else {
                    continue;
                };
                if let Same::Proved(_) = same_address(ctx, &asked.at, &at, &asked.ty, asked.origin)?
                {
                    same.push(number);
                }
            }
        }
        match same.as_slice() {
            [found] => {
                return Ok(Ok(Node::Leaf(Leaf {
                    found: *found,
                    cast,
                })));
            }
            [] => {}
            _ => return Ok(Err(Stop::Nothing)),
        }
    }
    let Some(level) = scrutinee(ctx, asked, held)? else {
        return Ok(Err(Stop::Nothing));
    };
    *count = count.saturating_add(1);
    if *count > MAX_SCRUTINEES {
        return Ok(Err(Stop::TooMany));
    }
    let mut cases = Vec::new();
    for ctor in constructors_of(ctx, level)?.1 {
        let under = checker_branch(ctx, level, ctor, asked.origin, &mut |ctx| {
            plan(ctx, asked, held, count, false)
        })?;
        match under {
            None => {}
            Some(CheckerBranch { made: Ok(node), .. }) => cases.push((ctor, node)),
            Some(CheckerBranch {
                made: Err(stop), ..
            }) => return Ok(Err(stop)),
        }
    }
    Ok(Ok(Node::Split(Split { level, cases })))
}

/// The type the local at `level` is of, and its constructors.
fn constructors_of(ctx: &mut Ctx, level: Lvl) -> Elab<(TypeConId, Vec<CtorId>)> {
    let Some(ty) = ctx.local_at(level).map(|local| local.ty.clone()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Value::TypeCon(type_con, _) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    match ctx.cx().signature().type_con(type_con) {
        Some(decl) => Ok((type_con, decl.ctors.to_vec())),
        None => Err(ElabError::Core(CoreError::BadId)),
    }
}

/// Every local the plan splits on.
fn levels(node: &Node, out: &mut Vec<Lvl>) {
    if let Node::Split(split) = node {
        out.push(split.level);
        for (_, under) in &split.cases {
            levels(under, out);
        }
    }
}

/// The binding in front of the statement that takes the tokens of the
/// plan apart by case, around what `body` makes (`lang.md` 4.6).
pub fn split_by_case(
    ctx: &mut Ctx,
    made: &Move,
    plan: &Plan,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    // A scrutinee that came into scope inside what was undone is gone: the
    // binding stands further in.
    let depth = ctx.depth();
    let mut split_on = Vec::new();
    levels(&plan.node, &mut split_on);
    if split_on.iter().any(|level| *level >= depth) {
        return Err(ElabError::Move(Box::new(made.clone())));
    }
    let origin = made.at;
    let mut held = Vec::with_capacity(plan.tokens.len());
    for token in &plan.tokens {
        let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        held.push(ty);
    }
    let outer = ctx.env().clone();
    let mut types = Vec::with_capacity(held.len());
    for field in 0..held.len() {
        let mut each = |ctx: &mut Ctx, leaf: Leaf| field_type(ctx, plan, &held, leaf, field);
        let joined = join(ctx, &plan.node, origin, (&outer, depth), &mut each, 0)?;
        types.push(joined);
    }
    let tuple_ty = tuple_type(ctx, &types, origin)?;
    let tuple_ty = ctx.eval(tuple_ty)?;
    let value = binding_term(ctx, &plan.node, origin, plan, &tuple_ty)?;
    let loc = ctx.loc(origin);
    for token in &plan.tokens {
        let (path, _, _) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        crate::tokens::used_by(ctx, path, loc, CASE);
    }
    let name = ctx.made_name("case");
    with_tuple(
        ctx,
        (value, tuple_ty),
        name,
        origin,
        expected,
        None,
        &mut |ctx, _| body(ctx),
    )
}

/// The tokens of the set in the order a case gives them: the one it found,
/// then the others in the order of the set.
fn arrangement(found: usize, count: usize) -> Vec<usize> {
    let mut out = vec![found];
    out.extend((0..count).filter(|one| *one != found));
    out
}

/// The type of field `field` of the tuple in the case of `leaf`: the token
/// found is at the address asked where a proof put it there.
fn field_type(ctx: &mut Ctx, plan: &Plan, held: &[Value], leaf: Leaf, field: usize) -> Elab<Value> {
    let Some(ty) = arrangement(leaf.found, held.len())
        .get(field)
        .and_then(|at| held.get(*at))
        .cloned()
    else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    if field != 0 || !leaf.cast {
        return Ok(ty);
    }
    let (Some(at), Some((former, mut args))) = (&plan.at, former_of(ctx, &ty)?) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(slot) = args.get_mut(plan.place) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    *slot = at.clone();
    crate::memory::applied(ctx, former, args)
}

/// Runs `each` in the scope of every leaf under `node`, in order, and says
/// whether it held at all of them.
fn every_leaf(
    ctx: &mut Ctx,
    node: &Node,
    origin: Origin,
    each: &mut dyn FnMut(&mut Ctx, Leaf) -> Elab<bool>,
) -> Elab<bool> {
    match node {
        Node::Leaf(leaf) => each(ctx, *leaf),
        Node::Split(split) => {
            for (ctor, under) in &split.cases {
                let held = checker_branch(ctx, split.level, *ctor, origin, &mut |ctx| {
                    every_leaf(ctx, under, origin, each)
                })?;
                match held {
                    Some(CheckerBranch { made: true, .. }) => {}
                    Some(_) => return Ok(false),
                    None => return Err(ElabError::Core(CoreError::Malformed)),
                }
            }
            Ok(true)
        }
    }
}

/// What `read` gives in the scope of the first leaf under `node`.
fn first_leaf<T>(
    ctx: &mut Ctx,
    node: &Node,
    origin: Origin,
    read: &mut dyn FnMut(&mut Ctx, Leaf) -> Elab<T>,
) -> Elab<T> {
    match node {
        Node::Leaf(leaf) => read(ctx, *leaf),
        Node::Split(split) => {
            let Some((ctor, under)) = split.cases.first() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            match checker_branch(ctx, split.level, *ctor, origin, &mut |ctx| {
                first_leaf(ctx, under, origin, read)
            })? {
                Some(branch) => Ok(branch.made),
                None => Err(ElabError::Core(CoreError::Malformed)),
            }
        }
    }
}

/// One value for each leaf under `node`, which `each` gives in the scope of
/// the leaf, joined into one value of the scope `(env, depth)` where `node`
/// stands: the value every case gives, the head the cases share with each
/// argument joined, and otherwise a `match` on the scrutinee of `node`
/// over what each case gives.
fn join(
    ctx: &mut Ctx,
    node: &Node,
    origin: Origin,
    (env, depth): (&Env, Lvl),
    each: &mut dyn FnMut(&mut Ctx, Leaf) -> Elab<Value>,
    rec: u32,
) -> Elab<Value> {
    // The value as the first case gives it, as it is and then computed,
    // where it stands in the scope of `node`.
    for computed in [true, false] {
        let term = first_leaf(ctx, node, origin, &mut |ctx, found| {
            let mut value = each(ctx, found)?;
            if computed {
                value = ctx.force(&value)?;
            }
            Ok(quote(ctx.cx_mut(), depth, &value, QuoteMode::Folded).ok())
        })?;
        let Some(term) = term else {
            continue;
        };
        let value = ctx.eval_in(env, term)?;
        let every = every_leaf(ctx, node, origin, &mut |ctx, found| {
            let own = each(ctx, found)?;
            crate::call::converts_as_is(ctx, &value, &own)
        })?;
        if every {
            return Ok(value);
        }
    }
    let Node::Split(split) = node else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    // The head every case shares, with its arguments joined.
    if rec < MAX_READ {
        let first = first_leaf(ctx, node, origin, &mut |ctx, found| {
            let value = each(ctx, found)?;
            Ok(shape_of(&ctx.force(&value)?))
        })?;
        if let Some(shape) = first {
            let every = every_leaf(ctx, node, origin, &mut |ctx, found| {
                let value = each(ctx, found)?;
                Ok(shape_of(&ctx.force(&value)?).as_ref() == Some(&shape))
            })?;
            if every {
                let mut args = Vec::with_capacity(shape.arity);
                for number in 0..shape.arity {
                    let mut arg = |ctx: &mut Ctx, found: Leaf| {
                        let value = each(ctx, found)?;
                        arguments(&ctx.force(&value)?)
                            .and_then(|args| args.get(number).cloned())
                            .ok_or(ElabError::Core(CoreError::Malformed))
                    };
                    let next = rec.saturating_add(1);
                    args.push(join(ctx, node, origin, (env, depth), &mut arg, next)?);
                }
                return Ok(shape.with(args));
            }
        }
    }
    let term = case_match(ctx, split, origin, None, &mut |ctx, under| {
        let env = ctx.env().clone();
        let depth = ctx.depth();
        let value = join(ctx, under, origin, (&env, depth), each, rec)?;
        let ty = crate::memory::type_of_value(ctx, &value)
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        Ok((ctx.quote(&value)?, ty))
    })?;
    ctx.eval_in(env, term)
}

/// The head of a value a join goes inside.
#[derive(Clone, PartialEq, Eq)]
struct Shape {
    head: ShapeHead,
    arity: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ShapeHead {
    TypeCon(TypeConId),
    Ctor(CtorId),
    Global(GlobalId),
}

impl Shape {
    /// The value of this head over `args`.
    fn with(&self, args: Vec<Value>) -> Value {
        match self.head {
            ShapeHead::TypeCon(id) => Value::TypeCon(id, args.into()),
            ShapeHead::Ctor(id) => Value::Ctor(id, args.into()),
            ShapeHead::Global(id) => Value::Rigid(Head::Global(id), vec![Elim::App(args.into())]),
        }
    }
}

/// The head of a value a join goes inside: a type former, a constructor, or
/// a declared global applied once, which nothing unfolds.
fn shape_of(value: &Value) -> Option<Shape> {
    let (head, arity) = match value {
        Value::TypeCon(id, args) => (ShapeHead::TypeCon(*id), args.len()),
        Value::Ctor(id, args) => (ShapeHead::Ctor(*id), args.len()),
        Value::Rigid(Head::Global(id), spine) => match spine.as_slice() {
            [Elim::App(args)] => (ShapeHead::Global(*id), args.len()),
            _ => return None,
        },
        _ => return None,
    };
    Some(Shape { head, arity })
}

/// The arguments under the head of a value.
fn arguments(value: &Value) -> Option<Vec<Value>> {
    match value {
        Value::TypeCon(_, args) | Value::Ctor(_, args) => Some(args.to_vec()),
        Value::Rigid(Head::Global(_), spine) => match spine.as_slice() {
            [Elim::App(args)] => Some(args.to_vec()),
            _ => None,
        },
        _ => None,
    }
}

/// What makes the body of each branch of a `match` the checker writes, with
/// its type.
type Branch<'a> = &'a mut dyn FnMut(&mut Ctx, &Node) -> Elab<(TermId, Value)>;

/// The `match` on the scrutinee of `split`, in the scope where it stands,
/// with what `branch` makes in each case and its type. The motive is
/// `motive` where it is given, and otherwise the type the first case gives,
/// which mentions nothing of the case.
fn case_match(
    ctx: &mut Ctx,
    split: &Split,
    origin: Origin,
    motive: Option<&Value>,
    branch: Branch<'_>,
) -> Elab<TermId> {
    let depth = ctx.depth();
    let Some(ix) = split.level.to_index(depth) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let scrutinee = ctx.add(Term::Var(ix), origin);
    let (type_con, _) = constructors_of(ctx, split.level)?;
    let mut motive = motive.cloned();
    let mut branches = Vec::with_capacity(split.cases.len());
    for (ctor, under) in &split.cases {
        let Some(made) = checker_branch(ctx, split.level, *ctor, origin, &mut |ctx| {
            branch(ctx, under)
        })?
        else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let CheckerBranch {
            names,
            hypotheses,
            made: (body, ty),
        } = made;
        if motive.is_none() {
            motive = Some(ty);
        }
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses: Vec<Binder> = hypotheses;
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        branches.push(BranchData {
            ctor: Some(*ctor),
            names,
            hypotheses,
            body,
        });
    }
    let Some(motive) = motive else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    // The motive stands under one binder, the scrutinee, and says nothing
    // of it: the branch defines the scrutinee, which is a local.
    let under = Lvl(depth.0.saturating_add(1));
    let motive = quote(ctx.cx_mut(), under, &motive, QuoteMode::Folded)
        .map_err(|_| ElabError::Core(CoreError::Malformed))?;
    let branches = ctx.cx_mut().store_mut().add_branches(&branches);
    let motive_name = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(type_con),
        motive_name,
        motive,
        branches,
        default: None,
    });
    Ok(ctx.add(Term::Match(id), origin))
}

/// `(found: T0, rest: T1, ...)`, the tuple type of the binding, from the
/// type of each field, which mentions no field before it.
fn tuple_type(ctx: &mut Ctx, types: &[Value], origin: Origin) -> Elab<TermId> {
    let depth = ctx.depth();
    let mut binders = Vec::with_capacity(types.len());
    for (number, ty) in types.iter().enumerate() {
        let under = Lvl(depth
            .0
            .saturating_add(u32::try_from(number).unwrap_or(u32::MAX)));
        let term = quote(ctx.cx_mut(), under, ty, QuoteMode::Folded)?;
        let name = ctx.made_name(match number {
            0 => "found",
            _ => "rest",
        });
        binders.push(Binder::new(name, term, Written::Tracked, false));
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::TupleTy(telescope, None), origin))
}

/// The value of the binding: a `match` on each scrutinee, with the tuple of
/// the set in the order each case gives it, the token found first, cast to
/// the address asked where a proof put it there.
fn binding_term(
    ctx: &mut Ctx,
    node: &Node,
    origin: Origin,
    plan: &Plan,
    tuple_ty: &Value,
) -> Elab<TermId> {
    let leaf = match node {
        Node::Leaf(leaf) => *leaf,
        Node::Split(split) => {
            return case_match(ctx, split, origin, Some(tuple_ty), &mut |ctx, under| {
                let term = binding_term(ctx, under, origin, plan, tuple_ty)?;
                Ok((term, tuple_ty.clone()))
            });
        }
    };
    let mut fields = Vec::with_capacity(plan.tokens.len());
    for (field, at) in arrangement(leaf.found, plan.tokens.len())
        .into_iter()
        .enumerate()
    {
        let Some(token) = plan.tokens.get(at) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let (mut term, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        if field == 0 && leaf.cast {
            term = cast_to_asked(ctx, plan, (term, &ty), origin)?;
        }
        fields.push(term);
    }
    let ty = ctx.quote(tuple_ty)?;
    let range = ctx.cx_mut().store_mut().add_terms(&fields);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}

/// A token cast to the address asked along the proof that 3.2 gives under
/// its case.
fn cast_to_asked(
    ctx: &mut Ctx,
    plan: &Plan,
    (term, ty): (TermId, &Value),
    origin: Origin,
) -> Elab<TermId> {
    let Some(at) = &plan.at else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(address) = former_of(ctx, ty)?.and_then(|(_, args)| args.get(plan.place).cloned())
    else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Same::Proved(proof) = same_address(ctx, at, &address, &plan.ty, origin)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    match crate::equal_types::cast_along(ctx, origin, term, ty, (plan.place, at), proof)? {
        Some((cast, _)) => Ok(cast),
        None => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// LUS9006: a request whose address is stuck on more scrutinees than the
/// checker splits on (`lang.md` 4.6).
fn too_many(ctx: &mut Ctx, (at, binder): (Origin, &str)) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::CONTENT_SPLIT_TOO_OFTEN,
            ctx.loc(at),
            format!(
                "`{binder}` is at an address stuck on more than {MAX_SCRUTINEES} scrutinees: \
                 write a `match` on one of them around the statement"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("scrutinees", Data::str(MAX_SCRUTINEES.to_string())),
    )
}
