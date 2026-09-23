//! Typing: one rule for each variant of the core's `Term`, and the check of
//! each global, type former and constructor of the signature. Every subterm
//! is checked before the term that holds it, and "is a type" means its type
//! is a `Sort`. Typing counts no marks; the marks are checked apart.

use std::rc::Rc;

use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, Mark, Origin, TermId, TypeConId};

use crate::value::Value;
use crate::{Kernel, Refusal, Why};

/// One local in scope: its type, its mark, and its value when it is defined,
/// as a `let` is or as a `match` defines the variables its unification bound
/// (`lang.md` 2.6).
#[derive(Clone, Debug)]
pub struct Local {
    /// The type of the local.
    pub ty: Value,
    /// Its mark (`lang.md` 1.1).
    pub mark: Mark,
    /// Its value, when it is defined.
    pub definition: Option<Value>,
}

/// The locals in scope, the first bound first. A local's de Bruijn level is
/// its place in the list.
#[derive(Clone, Debug, Default)]
pub struct Context {
    locals: Vec<Rc<Local>>,
}

impl Context {
    /// The context with no local, where every global's type is checked.
    pub fn new() -> Self {
        Context::default()
    }

    /// This context with one more local, bound last.
    pub fn push(&self, local: Local) -> Self {
        let mut locals = self.locals.clone();
        locals.push(Rc::new(local));
        Context { locals }
    }

    /// How many locals are in scope: the level the next one gets.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.locals.len()).unwrap_or(u32::MAX))
    }

    /// The local at the level `lvl`, or `None` when it is not in scope.
    pub fn at_level(&self, lvl: Lvl) -> Option<&Local> {
        self.locals.get(lvl.0 as usize).map(|local| &**local)
    }

    /// The local that the index `ix` means, or `None` when it reaches past
    /// the context.
    pub fn at_index(&self, ix: Ix) -> Option<&Local> {
        self.at_level(Lvl::of_index(self.depth(), ix)?)
    }
}

/// The type of `term` in `cx`, after its subterms are checked. It is not
/// built yet and refuses with `Why::NotBuilt`.
pub fn type_of(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Value, Refusal> {
    let _ = cx;
    Err(kernel.refuse_at(term, Why::NotBuilt))
}

/// Checks that `term` has the type `expected` in `cx`: its type, as
/// `type_of` finds it, converts with `expected` (`Why::Mismatch` else). It is
/// not built yet and refuses with `Why::NotBuilt`.
pub fn check(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    let _ = (cx, expected);
    Err(kernel.refuse_at(term, Why::NotBuilt))
}

/// Checks one global: its type is a type in the empty context, and its body,
/// when it has one, checks against its type. It is not built yet and
/// refuses with `Why::NotBuilt`.
pub fn check_global(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

/// Checks one type former: its parameters and indices are telescopes of
/// types, and its level is at least the level of every field of every
/// constructor (`lang.md` 1.4). It is not built yet and refuses with
/// `Why::NotBuilt`.
pub fn check_type_con(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

/// Checks one constructor: its fields are a telescope under the parameters of
/// its type, and its result indices check against the index telescope. It is
/// not built yet and refuses with `Why::NotBuilt`.
pub fn check_ctor(kernel: &mut Kernel, id: CtorId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::term::Term;

    use crate::testing::Program;
    use crate::value::ValueKind;

    fn local(n: u64) -> Local {
        Local {
            ty: Value::new(ValueKind::U64(n)),
            mark: Mark::Many,
            definition: None,
        }
    }

    fn number(local: Option<&Local>) -> Option<u64> {
        match local?.ty.kind() {
            ValueKind::U64(n) => Some(*n),
            _ => None,
        }
    }

    #[test]
    fn a_local_is_found_by_its_level_and_by_its_index() {
        let cx = Context::new().push(local(0)).push(local(1));
        assert_eq!(cx.depth(), Lvl(2));
        assert_eq!(number(cx.at_level(Lvl(0))), Some(0));
        assert_eq!(number(cx.at_index(Ix(0))), Some(1));
        assert_eq!(number(cx.at_index(Ix(1))), Some(0));
        assert!(cx.at_index(Ix(2)).is_none());
        assert!(cx.at_level(Lvl(2)).is_none());
    }

    #[test]
    fn pushing_keeps_the_context_it_extends() {
        let outer = Context::new().push(local(7));
        let inner = outer.push(local(8));
        assert_eq!(outer.depth(), Lvl(1));
        assert_eq!(inner.depth(), Lvl(2));
    }

    #[test]
    fn typing_is_not_built_yet() {
        let mut program = Program::new();
        let term = program.store.add(Term::U64(1), Origin(3));
        let mut kernel = program.kernel();
        let cx = Context::new();
        let whys = [
            type_of(&mut kernel, &cx, term).err(),
            check(&mut kernel, &cx, term, &Value::new(ValueKind::U64(1))).err(),
            check_global(&mut kernel, GlobalId::new(0)).err(),
            check_type_con(&mut kernel, TypeConId::new(0)).err(),
            check_ctor(&mut kernel, CtorId::new(0)).err(),
        ];
        for refused in whys {
            assert_eq!(refused.map(|refusal| refusal.why), Some(Why::NotBuilt));
        }
    }
}
