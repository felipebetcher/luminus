//! `Objective`, the judgment on a type that a content any thread opens owes
//! (`lang.md` 3.8): a value of the type does not depend on what a thread has
//! seen.
//!
//! The judgment looks at the type. A declared type is objective or not by
//! the list of 3.8, and one the list does not name by its class: `*` and `0`
//! are, `1` and `tracked` are not. A `type` and a tuple type are objective
//! when the type of every field is. What the rules do not decide, a type
//! variable, an application of one or of a projection, a call that does not
//! reduce, is objective when a fact in scope says so of that very type.

use lus_core::ids::{GlobalId, MatchId, Origin, TypeConId};
use lus_core::signature::GlobalKind;

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{binder_type, binders, enter, leave, whnf};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// `P` when `fact` is `Objective(P)`.
pub(crate) fn objective_of(kernel: &mut Kernel, fact: &Value) -> Result<Option<Value>, Refusal> {
    let Some(objective) = kernel.signature.builtins().objective else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    Ok(match normal.kind() {
        ValueKind::Global(id, spine) if *id == objective => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// True when the type `ty`, under the locals of `cx`, is objective by the
/// judgment of `lang.md` 3.8. `known` are the facts the hole reads, each the
/// type of one: an `Objective(X)` among them says it of `X`.
pub(crate) fn objective(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    let mut judgment = Judgment {
        known,
        formers: Vec::new(),
        matches: Vec::new(),
    };
    judgment.judge(kernel, cx, ty)
}

struct Judgment<'a> {
    known: &'a [Value],
    /// The formers being looked at, each with the parameters that make
    /// `Self`.
    formers: Vec<(TypeConId, Vec<Value>)>,
    /// The `match`es that do not reduce whose branches are being read.
    matches: Vec<MatchId>,
}

impl Judgment<'_> {
    fn judge(&mut self, kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<bool, Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let found = self.judge_type(kernel, cx, ty);
        leave(kernel);
        found
    }

    fn judge_type(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        ty: &Value,
    ) -> Result<bool, Refusal> {
        let normal = whnf(kernel, ty)?;
        if let Some(answer) = self.by_rules(kernel, cx, &normal)? {
            return Ok(answer);
        }
        // Not decided by looking at the type: a fact in scope says it.
        for fact in self.known {
            if let Some(of) = objective_of(kernel, fact)?
                && (conv(kernel, cx.depth(), &of, ty)? || conv(kernel, cx.depth(), &of, &normal)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What the rules say of a type in weak head normal form, `None` where
    /// they do not decide.
    fn by_rules(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        normal: &Value,
    ) -> Result<Option<bool>, Refusal> {
        // A `match` that does not reduce is objective when each of its
        // branches is. One that a branch holds again, on a piece of what it
        // took apart, counts as `Self` does.
        if let Some((id, bodies)) = class::waiting_match(kernel, cx, normal)? {
            if self.matches.contains(&id) {
                return Ok(Some(true));
            }
            self.matches.push(id);
            let mut answer = Ok(true);
            for (inner, body) in &bodies {
                answer = self.judge(kernel, inner, body);
                if !matches!(answer, Ok(true)) {
                    break;
                }
            }
            self.matches.pop();
            return answer.map(Some);
        }
        match normal.kind() {
            ValueKind::Global(id, spine)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_))) =>
            {
                self.declared(kernel, cx, normal, *id, spine)
            }
            ValueKind::Array(elem, _) => Ok(Some(self.judge(kernel, cx, elem)?)),
            // A function type holds no token, and neither does a type, the
            // value of a field of a sort.
            ValueKind::Pi(..) | ValueKind::Sort(..) => Ok(Some(true)),
            ValueKind::TupleTy(telescope, _) => Ok(Some(self.fields(kernel, cx, telescope)?)),
            ValueKind::TypeCon(id, args) => self.type_con(kernel, cx, *id, args),
            _ => Ok(None),
        }
    }

    /// A declared type or former: `At` is objective whatever it holds, an
    /// `Array` when its element is, a type the list names as the list says,
    /// and any other by its class. A call of a definition is not decided.
    fn declared(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        normal: &Value,
        id: GlobalId,
        spine: &[Elim],
    ) -> Result<Option<bool>, Refusal> {
        let builtins = *kernel.signature.builtins();
        if kernel.signature.global(id).map(|decl| decl.kind) != Some(GlobalKind::Extern) {
            return Ok(None);
        }
        if Some(id) == builtins.at {
            return Ok(Some(true));
        }
        if Some(id) == builtins.array {
            return match spine {
                [Elim::App(args)] => match args.first() {
                    Some(elem) => Ok(Some(self.judge(kernel, cx, elem)?)),
                    None => Ok(None),
                },
                _ => Ok(None),
            };
        }
        if let Some(answer) = kernel.signature.objective_by_name(id) {
            return Ok(Some(answer));
        }
        Ok(match class::class_of(kernel, cx, normal)? {
            Class4::Many | Class4::Zero => Some(true),
            Class4::One | Class4::Tracked => Some(false),
            Class4::Unknown | Class4::Absent | Class4::Once => None,
        })
    }

    /// True when the type of every field of a telescope is objective, the
    /// erased fields too: a fact held in a content is part of it.
    fn fields(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        telescope: &Telescope,
    ) -> Result<bool, Refusal> {
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(kernel, telescope, binder, &vars)?;
            if !self.judge(kernel, &inner, &ty)? {
                return Ok(false);
            }
            vars.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Ok(true)
    }

    /// The rule of a `type`: the type of every field of every constructor is
    /// objective, `Self` counting as one that is. `Self` is the former at
    /// the same parameters. `None` when the former is short of arguments.
    fn type_con(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        id: TypeConId,
        args: &[Value],
    ) -> Result<Option<bool>, Refusal> {
        let store = kernel.store;
        let Some(decl) = kernel.signature.type_con(id) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let ctors = decl.ctors.clone();
        let count = store.telescope_len(decl.params) as usize;
        let arity = count + store.telescope_len(decl.indices) as usize;
        if args.len() != arity {
            return Ok(None);
        }
        let params = args.get(..count).unwrap_or(&[]).to_vec();
        for (former, held) in &self.formers {
            if *former == id && same(kernel, cx, held, &params)? {
                return Ok(Some(true));
            }
        }
        self.formers.push((id, params.clone()));
        let mut answer = Ok(true);
        for ctor in ctors {
            let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
                answer = Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                break;
            };
            let telescope = Telescope::of_term(Env::new().extend(&params), fields);
            answer = self.fields(kernel, cx, &telescope);
            if !matches!(answer, Ok(true)) {
                break;
            }
        }
        self.formers.pop();
        answer.map(Some)
    }
}

/// True when two lists of parameters are the same, each convertible with
/// the other.
pub(crate) fn same(
    kernel: &mut Kernel,
    cx: &Context,
    one: &[Value],
    other: &[Value],
) -> Result<bool, Refusal> {
    if one.len() != other.len() {
        return Ok(false);
    }
    for (a, b) in one.iter().zip(other) {
        if !conv(kernel, cx.depth(), a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}
