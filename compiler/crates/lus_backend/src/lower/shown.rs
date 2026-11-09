//! A kernel value written in the surface syntax, for what an error of the
//! lowering shows: the type with no layout, the value it is stuck on, the
//! length that runs (LUS6002). The kernel adds no term to the store, so a
//! value is written as it stands and is never read back into a term.
//!
//! A value is written as the checker's printer writes the term it came
//! from, as far as a value keeps it: a global that is not unfolded is its
//! name, so `Slot(n)` shows as the source writes it. An argument a call
//! leaves out is left out, and one given by name is written `name = e`
//! (`lang.md` 2.3). What has no word in the source is written `_`.

use lus_kernel::eval;
use lus_term::ids::{CtorId, GlobalId, Lvl, Name, Origin, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, PiClass, Role, Term, Written};

use super::judge::{Closure, Elim, Judge, Telescope, Value, ValueKind};

/// How deep a value is written. A value nested deeper is cut off with `…`:
/// the text is for a reader, and no reader follows it that far.
const MOST_DEPTH: u32 = 32;

/// `value` written in the surface syntax, under the locals named `scope`,
/// outermost first: the variable of level `i` is `scope[i]`. A variable no
/// name stands for, the placeholder of a key among them, is written `_`.
pub fn shown(
    judge: &mut Judge<'_>,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    value: &Value,
) -> String {
    let mut writer = Writer {
        judge,
        names,
        scope: scope.iter().map(|name| names(*name)).collect(),
        out: String::new(),
    };
    writer.value(value, 0);
    writer.out
}

/// Who calls, which says how each argument is written.
#[derive(Clone, Copy)]
enum Callee {
    Global(GlobalId),
    TypeCon(TypeConId),
    Ctor(CtorId),
    Other,
}

struct Writer<'a, 'k> {
    judge: &'a mut Judge<'k>,
    names: &'a dyn Fn(Name) -> String,
    /// The name of each variable, by its level.
    scope: Vec<String>,
    out: String,
}

impl Writer<'_, '_> {
    fn value(&mut self, value: &Value, depth: u32) {
        if depth >= MOST_DEPTH {
            self.out.push('…');
            return;
        }
        let next = depth.saturating_add(1);
        let start = self.out.len();
        match value.kind() {
            ValueKind::Var(lvl, spine) => {
                self.variable(*lvl);
                self.spine(Callee::Other, spine, next, start);
            }
            ValueKind::Global(id, spine, _)
                if Some(*id) == self.judge.signature.builtins().global(Known::PreludeArray)
                    && let [Elim::App(args)] = spine.as_ref()
                    && let [elem, length] = args.as_ref() =>
            {
                self.array(elem, length, next);
            }
            ValueKind::Global(id, spine, _) => {
                let text = match self.judge.signature.global(*id) {
                    Some(decl) => (self.names)(decl.name),
                    None => "_".to_string(),
                };
                self.out.push_str(&text);
                self.spine(Callee::Global(*id), spine, next, start);
            }
            ValueKind::TypeCon(id, args, _) => {
                let text = match self.judge.signature.type_con(*id) {
                    Some(decl) => (self.names)(decl.name),
                    None => "_".to_string(),
                };
                self.out.push_str(&text);
                if !args.is_empty() {
                    self.args(Callee::TypeCon(*id), args, next);
                }
            }
            ValueKind::Ctor(id, args, _) => {
                let text = match self.judge.signature.ctor(*id) {
                    Some(decl) => (self.names)(decl.name),
                    None => "_".to_string(),
                };
                self.out.push('.');
                self.out.push_str(&text);
                if self.written_count(Callee::Ctor(*id), args.len()) > 0 {
                    self.args(Callee::Ctor(*id), args, next);
                }
            }
            ValueKind::Sort(_, class) => {
                let class = class.as_str();
                if !class.is_empty() {
                    self.out.push_str(class);
                    self.out.push(' ');
                }
                self.out.push_str("Type");
            }
            ValueKind::Pi(telescope, result, class) => {
                self.out.push_str(match class {
                    PiClass::Zero => "ghost function ",
                    PiClass::Tracked => "tracked function ",
                    PiClass::Computed => "function ",
                });
                let bound = self.telescope(telescope, next);
                self.out.push_str(" -> ");
                self.closure(result, &bound, next);
                self.unbind(bound.len());
            }
            ValueKind::Lam(telescope, body) => {
                self.out.push_str("function ");
                let bound = self.telescope(telescope, next);
                self.out.push_str(" { ");
                self.closure(body, &bound, next);
                self.out.push_str("; }");
                self.unbind(bound.len());
            }
            ValueKind::TupleTy(telescope, class) => {
                if let Some(class) = class {
                    self.out.push_str(class.as_str());
                    self.out.push(' ');
                }
                let bound = self.telescope(telescope, next);
                self.unbind(bound.len());
            }
            ValueKind::Tuple(fields) => {
                self.out.push('(');
                for (at, field) in fields.iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    self.value(field, next);
                }
                self.out.push(')');
            }
            ValueKind::Nat(number) => self.out.push_str(&number.to_string()),
            ValueKind::Integer(ty, bits) => self.out.push_str(&ty.number_text(*bits)),
            ValueKind::Str(id) | ValueKind::Bytes(id) => {
                let text = match self.judge.store.str_bytes(*id) {
                    Some(bytes) => quoted(bytes),
                    None => "_".to_string(),
                };
                self.out.push_str(&text);
            }
            ValueKind::Array(elem, length) => self.array(elem, length, next),
            ValueKind::Frame(at) => {
                self.out.push_str("Frame(");
                self.value(at, next);
                self.out.push(')');
            }
            ValueKind::ConstantAt(id) => {
                let text = match self.judge.signature.global(*id) {
                    Some(decl) => (self.names)(decl.name),
                    None => "_".to_string(),
                };
                self.out.push_str(&text);
                self.out.push_str(".pointer");
            }
            ValueKind::ValueAt(_, value) => {
                self.value(value, next);
                self.out.push_str(".pointer");
            }
            ValueKind::Decided(_, spine, _) => {
                self.out.push('_');
                self.spine(Callee::Other, spine, next, start);
            }
            // What the checker writes and the source has no word for.
            _ => self.out.push('_'),
        }
    }

    /// `Array(T, n)`, its length written as a number is (`lang.md` 2.10).
    fn array(&mut self, elem: &Value, length: &Value, depth: u32) {
        self.out.push_str("Array(");
        self.value(elem, depth);
        self.out.push_str(", ");
        self.number(length, depth);
        self.out.push(')');
    }

    /// A `Natural` where its place reads a number: `natural(x)` of an
    /// integer `x` is written `x`, as the source writes it there
    /// (`lang.md` 2.12).
    fn number(&mut self, value: &Value, depth: u32) {
        let natural = self
            .judge
            .signature
            .builtins()
            .global(Known::FixedIntegersNatural);
        if let ValueKind::Global(id, spine, _) = value.kind()
            && Some(*id) == natural
            && let [Elim::App(args)] = spine.as_ref()
            && let [_, x] = args.as_ref()
        {
            return self.value(x, depth);
        }
        self.value(value, depth);
    }

    fn variable(&mut self, lvl: Lvl) {
        let text = self
            .scope
            .get(lvl.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string());
        self.out.push_str(&text);
    }

    /// The eliminations waiting on a head: a call writes its arguments, a
    /// projection the number of its field, a `match` what it takes apart.
    /// What the head wrote starts at `start` of the text.
    fn spine(&mut self, callee: Callee, spine: &[Elim], depth: u32, start: usize) {
        let mut first = true;
        for elim in spine {
            match elim {
                Elim::App(args) => {
                    let callee = match first {
                        true => callee,
                        false => Callee::Other,
                    };
                    self.args(callee, args, depth);
                    first = false;
                }
                Elim::Proj(field) => {
                    self.out.push('.');
                    self.out.push_str(&field.to_string());
                }
                Elim::Match(..) => {
                    let taken = self.out.split_off(start.min(self.out.len()));
                    self.out.push_str("match ");
                    self.out.push_str(&taken);
                    self.out.push_str(" { … }");
                }
            }
        }
    }

    /// The arguments of a call, those a caller leaves out left out.
    fn args(&mut self, callee: Callee, args: &[Value], depth: u32) {
        let slots = self.slots(callee);
        self.out.push('(');
        let mut written = 0usize;
        for (at, arg) in args.iter().enumerate() {
            let slot = slots.get(at);
            if slot.is_some_and(|slot| slot.hidden) {
                continue;
            }
            if written > 0 {
                self.out.push_str(", ");
            }
            if let Some(name) = slot.and_then(|slot| slot.name.clone()) {
                self.out.push_str(&name);
                self.out.push_str(" = ");
            }
            self.value(arg, depth);
            written = written.saturating_add(1);
        }
        self.out.push(')');
    }

    /// How many of `count` arguments of `callee` a call writes.
    fn written_count(&self, callee: Callee, count: usize) -> usize {
        let slots = self.slots(callee);
        (0..count)
            .filter(|at| !slots.get(*at).is_some_and(|slot| slot.hidden))
            .count()
    }

    /// How a call writes each argument of `callee`, by the binders it takes.
    fn slots(&self, callee: Callee) -> Vec<Slot> {
        let store = self.judge.store;
        let signature = self.judge.signature;
        let of = |binders: &[Binder]| -> Vec<Slot> {
            binders
                .iter()
                .map(|binder| Slot::of(binder, self.names))
                .collect()
        };
        match callee {
            Callee::Global(id) => {
                let Some(decl) = signature.global(id) else {
                    return Vec::new();
                };
                match store.term(decl.ty) {
                    Some(Term::Pi(telescope, ..)) => of(store.telescope(telescope).unwrap_or(&[])),
                    _ => Vec::new(),
                }
            }
            Callee::TypeCon(id) => {
                let Some(decl) = signature.type_con(id) else {
                    return Vec::new();
                };
                let mut slots = of(store.telescope(decl.own_params).unwrap_or(&[]));
                slots.extend(of(store.telescope(decl.own_indices).unwrap_or(&[])));
                slots
            }
            // The parameters of the type come first, and are never written
            // (`lang.md` 2.3).
            Callee::Ctor(id) => {
                let Some(decl) = signature.ctor(id) else {
                    return Vec::new();
                };
                let params = signature
                    .type_con(decl.type_con)
                    .and_then(|owner| store.telescope(owner.own_params))
                    .map_or(0, <[Binder]>::len);
                let mut slots: Vec<Slot> = (0..params).map(|_| Slot::HIDDEN).collect();
                slots.extend(of(store.telescope(decl.own_fields).unwrap_or(&[])));
                slots
            }
            Callee::Other => Vec::new(),
        }
    }

    /// The binders of a telescope as `(name: T, ...)`, each type read with
    /// the binders before it as variables, which stay named after it.
    fn telescope(&mut self, telescope: &Telescope, depth: u32) -> Vec<Value> {
        let binders = match eval::binders(self.judge, telescope, Origin::CHECKER) {
            Ok(binders) => binders,
            Err(_) => {
                self.out.push_str("(…)");
                return Vec::new();
            }
        };
        self.out.push('(');
        let mut bound: Vec<Value> = Vec::with_capacity(binders.len());
        let mut shown = 0usize;
        for binder in &binders {
            let level = Lvl(u32::try_from(self.scope.len()).unwrap_or(u32::MAX));
            let ty = eval::binder_type(self.judge, telescope, binder, &bound);
            let name = (self.names)(binder.name);
            if binder.role != Role::Implicit {
                if shown > 0 {
                    self.out.push_str(", ");
                }
                self.out.push_str(&name);
                self.out.push_str(": ");
                self.out.push_str(match binder.written {
                    Written::None => "",
                    Written::Ghost => "ghost ",
                    Written::Once => "linear ",
                    Written::Tracked => "tracked ",
                });
                match ty {
                    Ok(ty) => self.value(&ty, depth),
                    Err(_) => self.out.push('…'),
                }
                shown = shown.saturating_add(1);
            }
            self.scope.push(name);
            bound.push(Value::var(level));
        }
        self.out.push(')');
        bound
    }

    fn closure(&mut self, closure: &Closure, bound: &[Value], depth: u32) {
        match eval::open(self.judge, closure, bound, Origin::CHECKER) {
            Ok(value) => self.value(&value, depth),
            Err(_) => self.out.push('…'),
        }
    }

    fn unbind(&mut self, count: usize) {
        let keep = self.scope.len().saturating_sub(count);
        self.scope.truncate(keep);
    }
}

/// How a call writes one argument: left out, by its position, or by its
/// name.
#[derive(Clone)]
struct Slot {
    hidden: bool,
    name: Option<String>,
}

impl Slot {
    const HIDDEN: Slot = Slot {
        hidden: true,
        name: None,
    };

    fn of(binder: &Binder, names: &dyn Fn(Name) -> String) -> Slot {
        match binder.role {
            Role::Implicit | Role::Defaulted | Role::Found => Slot::HIDDEN,
            Role::Positional => Slot {
                hidden: false,
                name: None,
            },
            Role::Named | Role::Written { .. } => Slot {
                hidden: false,
                name: Some(names(binder.name)),
            },
        }
    }
}

/// A string literal as the source writes it.
fn quoted(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_add(2));
    out.push('"');
    for &byte in bytes {
        match byte {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(char::from(byte)),
            other => out.push_str(&format!("\\x{other:02x}")),
        }
    }
    out.push('"');
    out
}
