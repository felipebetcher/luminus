//! `depth`, the largest bound of a `Mask` that a type reaches (`lang.md`
//! 3.6). A goal `Lt(depth(P), level)` is one `Lt(bound, level)` for each
//! bound that `P` reaches, so what is computed here is the list of those
//! bounds, in the order the type gives them.
//!
//! A bound may stand under binders the goal does not have, a field of a
//! `type` after the fields before it, so each bound comes with the context
//! it is read in.

use lus_core::ids::{GlobalId, MatchId, Origin, TypeConId};
use lus_core::signature::GlobalKind;

use crate::class::{self, Class4};
use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf};
use crate::objective::same;
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// `(P, level)` when `goal` is `Lt(depth(P), level)`, which computes to
/// `Le(.Succ(depth(P)), level)`.
pub(crate) fn goal_on_depth(
    kernel: &mut Kernel,
    goal: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let (Some(le), Some(succ), Some(depth)) = (builtins.le, builtins.succ, builtins.depth) else {
        return Ok(None);
    };
    let normal = whnf(kernel, goal)?;
    let (above, level) = match normal.kind() {
        ValueKind::TypeCon(id, args) if *id == le => match args.as_slice() {
            [above, level] => (above.clone(), level.clone()),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let above = whnf(kernel, &above)?;
    let of = match above.kind() {
        ValueKind::Ctor(id, args) if *id == succ => match args.as_slice() {
            [of] => whnf(kernel, of)?,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(match of.kind() {
        ValueKind::Global(id, spine) if *id == depth => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [content] => Some((content.clone(), level)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// `Lt(bound, level)`, as it computes: `Le(.Succ(bound), level)`. `None`
/// when the prelude does not define `Le` or `Nat`.
pub(crate) fn below(kernel: &Kernel, bound: Value, level: Value) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let (le, succ) = (builtins.le?, builtins.succ?);
    let above = Value::new(ValueKind::Ctor(succ, vec![bound]));
    Some(Value::new(ValueKind::TypeCon(le, vec![above, level])))
}

/// The bounds the type `ty`, under the locals of `cx`, reaches by the rules
/// of `lang.md` 3.6, in the order the type gives them, each with the context
/// it stands in. A part of the type that nothing computes reaches `depth` of
/// itself.
pub(crate) fn reaches(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
) -> Result<Vec<(Context, Value)>, Refusal> {
    let mut reach = Reach {
        bounds: Vec::new(),
        formers: Vec::new(),
        matches: Vec::new(),
    };
    reach.walk(kernel, cx, ty)?;
    Ok(reach.bounds)
}

struct Reach {
    bounds: Vec<(Context, Value)>,
    /// The formers being looked at, each with its parameters. One met again
    /// at the same parameters reaches nothing that is not listed already.
    formers: Vec<(TypeConId, Vec<Value>)>,
    /// The `match`es that do not reduce whose branches are being read.
    matches: Vec<MatchId>,
}

impl Reach {
    fn walk(&mut self, kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<(), Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let done = self.walk_type(kernel, cx, ty);
        leave(kernel);
        done
    }

    fn walk_type(&mut self, kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<(), Refusal> {
        let normal = whnf(kernel, ty)?;
        // A `match` that does not reduce reaches what each of its branches
        // reaches.
        if let Some((id, bodies)) = class::waiting_match(kernel, cx, &normal)? {
            if self.matches.contains(&id) {
                return Ok(());
            }
            self.matches.push(id);
            let mut done = Ok(());
            for (inner, body) in &bodies {
                done = self.walk(kernel, inner, body);
                if done.is_err() {
                    break;
                }
            }
            self.matches.pop();
            return done;
        }
        match normal.kind() {
            ValueKind::Global(id, spine)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                    && kernel.signature.global(*id).map(|decl| decl.kind)
                        == Some(GlobalKind::Extern) =>
            {
                self.declared(kernel, cx, *id, spine)
            }
            ValueKind::Array(elem, _) => self.walk(kernel, cx, elem),
            ValueKind::TupleTy(telescope, _) => self.fields(kernel, cx, telescope),
            ValueKind::TypeCon(id, args) => self.type_con(kernel, cx, *id, args),
            // A function type that is erased or tracked reaches what its
            // binders and its result reach. One that runs is a code address.
            ValueKind::Pi(telescope, closure, _) => {
                if class::class_of(kernel, cx, &normal)? != Class4::Zero {
                    return Ok(());
                }
                let (inner, vars) = self.fields_under(kernel, cx, telescope)?;
                let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                self.walk(kernel, &inner, &result)
            }
            // What nothing computes: a variable, an application of one, a
            // call that does not reduce. Its depth is an atom of 3.1.
            ValueKind::Var(..)
            | ValueKind::Global(..)
            | ValueKind::Fix(..)
            | ValueKind::Decided(..) => {
                if let Some(depth) = kernel.signature.builtins().depth {
                    let atom = Value::new(ValueKind::Global(depth, vec![Elim::App(vec![normal])]));
                    self.bounds.push((cx.clone(), atom));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// A declared type or former. A `Mask` reaches its bound, a `Trade` what
    /// `Give` and `Get` reach and then its bound, an `Invariant` nothing.
    /// Any other reaches what its type parameters reach, in order.
    fn declared(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        id: GlobalId,
        spine: &[Elim],
    ) -> Result<(), Refusal> {
        let builtins = *kernel.signature.builtins();
        let args: &[Value] = match spine {
            [Elim::App(args)] => args,
            _ => &[],
        };
        if Some(id) == builtins.invariant {
            return Ok(());
        }
        if Some(id) == builtins.mask {
            if let [_, bound] = args {
                self.bounds.push((cx.clone(), bound.clone()));
            }
            return Ok(());
        }
        if Some(id) == builtins.trade {
            if let [give, get, bound] = args {
                self.walk(kernel, cx, give)?;
                self.walk(kernel, cx, get)?;
                self.bounds.push((cx.clone(), bound.clone()));
            }
            return Ok(());
        }
        let Some(decl) = kernel.signature.global(id).copied() else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let mut ty = eval(kernel, &Env::new(), decl.ty)?;
        for elim in spine {
            let Elim::App(args) = elim else {
                return Ok(());
            };
            let normal = whnf(kernel, &ty)?;
            let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
                return Ok(());
            };
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            for (number, (binder, arg)) in list.iter().zip(args).enumerate() {
                let before = args.get(..number).unwrap_or(&[]);
                let param = binder_type(kernel, telescope, binder, before)?;
                self.parameter(kernel, cx, &param, arg)?;
            }
            ty = open(kernel, closure, args, Origin::CHECKER)?;
        }
        Ok(())
    }

    /// A parameter of a declared former, of type `param`, given `arg`. A
    /// type is read as it is, and a family of types under its binders. A
    /// parameter that is a value reaches nothing.
    fn parameter(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        param: &Value,
        arg: &Value,
    ) -> Result<(), Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let done = self.parameter_of(kernel, cx, param, arg);
        leave(kernel);
        done
    }

    fn parameter_of(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        param: &Value,
        arg: &Value,
    ) -> Result<(), Refusal> {
        let normal = whnf(kernel, param)?;
        match normal.kind() {
            ValueKind::Sort(..) => self.walk(kernel, cx, arg),
            ValueKind::Pi(telescope, closure, _) => {
                let (inner, vars) = class::open_binders(kernel, cx, telescope)?;
                let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                let member = eval::apply(kernel, arg, vars, Origin::CHECKER)?;
                self.parameter(kernel, &inner, &result, &member)
            }
            _ => Ok(()),
        }
    }

    /// What the types of the fields of a telescope reach, in order, each
    /// under the fields before it.
    fn fields(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        telescope: &Telescope,
    ) -> Result<(), Refusal> {
        self.fields_under(kernel, cx, telescope).map(|_| ())
    }

    /// The same, with the context under every field and the variables that
    /// stand for them.
    fn fields_under(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        telescope: &Telescope,
    ) -> Result<(Context, Vec<Value>), Refusal> {
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(kernel, telescope, binder, &vars)?;
            self.walk(kernel, &inner, &ty)?;
            vars.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Ok((inner, vars))
    }

    /// A `type` reaches what the types of the fields of its constructors
    /// reach, the constructors in order.
    fn type_con(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        id: TypeConId,
        args: &[Value],
    ) -> Result<(), Refusal> {
        let store = kernel.store;
        let Some(decl) = kernel.signature.type_con(id) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let ctors = decl.ctors.clone();
        let count = store.telescope_len(decl.params) as usize;
        let Some(params) = args.get(..count).map(<[Value]>::to_vec) else {
            return Ok(());
        };
        for (former, held) in &self.formers {
            if *former == id && same(kernel, cx, held, &params)? {
                return Ok(());
            }
        }
        self.formers.push((id, params.clone()));
        let mut done = Ok(());
        for ctor in ctors {
            let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
                done = Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                break;
            };
            let telescope = Telescope::of_term(Env::new().extend(&params), fields);
            done = self.fields(kernel, cx, &telescope);
            if done.is_err() {
                break;
            }
        }
        self.formers.pop();
        done
    }
}
