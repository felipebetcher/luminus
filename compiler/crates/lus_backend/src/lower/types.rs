//! The closed types of a program, each interned to a [`TypeKey`].
//!
//! Two types are one key when they are convertible, which conversion decides
//! on their values. The printed text is kept only to name a function or a
//! variant: two types can print alike and differ, or print apart and be
//! convertible, so it is never what decides.

use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, force};
use lus_core::ids::{Lvl, Name, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::print::print_term;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::Value;
use lus_core::zonk::has_unsolved_meta;

use super::TypeKey;

/// One interned type: its value in weak head normal form and its full normal
/// form as a term.
struct Entry {
    value: Value,
    term: TermId,
}

/// The table of closed types, numbered in the order they were first seen, so
/// that the numbering does not depend on anything but the walk that asks.
#[derive(Default)]
pub struct TypeKeys {
    entries: Vec<Entry>,
}

impl TypeKeys {
    /// A table that holds no type.
    pub fn new() -> Self {
        TypeKeys {
            entries: Vec::new(),
        }
    }

    /// The key of a closed type, the one it already has when a convertible
    /// type was interned before. A type with a free variable or an unsolved
    /// unknown is not closed and is `CoreError::Malformed`.
    pub fn key(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        ty: &Value,
    ) -> Result<TypeKey, CoreError> {
        let value = force(cx, ty.clone())?;
        // At depth 0 a variable has no index, so quoting refuses it with
        // `BadId`; that is the one way a free variable shows here.
        let term = match quote(cx, Lvl(0), &value, QuoteMode::Unfolded) {
            Ok(term) => term,
            Err(CoreError::BadId) => return Err(CoreError::Malformed),
            Err(other) => return Err(other),
        };
        if has_unsolved_meta(cx, term).is_some() {
            return Err(CoreError::Malformed);
        }
        let at = ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for (index, entry) in self.entries.iter().enumerate() {
            let answer = convert(cx, levels, at, &entry.value, &value, &mut NoSolving)?;
            if answer.is_equal() {
                return Ok(TypeKey(number(index)?));
            }
        }
        let key = TypeKey(number(self.entries.len())?);
        self.entries.push(Entry { value, term });
        Ok(key)
    }

    /// The value of the type a key was given for, or `None` for a key of
    /// another table.
    pub fn value(&self, key: TypeKey) -> Option<&Value> {
        self.entry(key).map(|entry| &entry.value)
    }

    /// The type of a key in normal form, as a closed term of `cx`.
    pub fn term(&self, key: TypeKey) -> Option<TermId> {
        self.entry(key).map(|entry| entry.term)
    }

    /// The type of a key in the surface syntax, in normal form. `names` gives
    /// the text of a name, which the core does not hold. A key of another
    /// table gives `?`.
    pub fn text(&self, cx: &Cx, names: &dyn Fn(Name) -> String, key: TypeKey) -> String {
        match self.entry(key) {
            Some(entry) => print_term(cx.store(), cx.signature(), names, entry.term),
            None => "?".to_string(),
        }
    }

    /// How many types the table holds.
    pub fn len(&self) -> u32 {
        // The table never holds more than `u32::MAX` types, since `key`
        // refuses the one past it.
        u32::try_from(self.entries.len()).unwrap_or(u32::MAX)
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn entry(&self, key: TypeKey) -> Option<&Entry> {
        self.entries.get(key.0 as usize)
    }
}

/// The number of the entry at `index`.
fn number(index: usize) -> Result<u32, CoreError> {
    u32::try_from(index).map_err(|_| CoreError::TooDeep)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::eval::eval;
    use lus_core::ids::{Mark, MetaId};
    use lus_core::meta::MetaMode;
    use lus_core::signature::GlobalKind;
    use lus_core::term::Unfold;
    use lus_core::testing::Prelude;
    use lus_core::value::Env;

    /// The value, or a test that fails saying what the core said.
    fn ok<T>(result: Result<T, CoreError>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("the core said: {error}"),
        }
    }

    /// The fixture with `u64`, `List(T)` and `Vec(T, xs: List(T))`, and the
    /// terms `u64`, `Nat`, `Vec(u64, nil)` and `Words`, an alias of
    /// `Vec(u64, nil)`.
    struct Fixture {
        p: Prelude,
        u64_ty: TermId,
        vec_nil: TermId,
        alias: TermId,
    }

    fn fixture() -> Fixture {
        let mut p = Prelude::new(true);
        let sort = p.b.sort();
        let u64_global =
            p.b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let u64_ty = p.b.global(u64_global);

        // List = type List(T: Type) { nil; cons(* head: T, * tail: List(T)); };
        let sort = p.b.sort();
        let t = p.b.erased("T", sort);
        let list = p.b.declare_type("List", &[t], &[]);
        let nil = p.b.declare_ctor(list, "nil", &[], &[]);
        let head_ty = p.b.var(0);
        let head = p.b.binder(Mark::Many, "head", head_ty);
        let list_head = p.b.type_con(list);
        let t_var = p.b.var(1);
        let tail_ty = p.b.app(list_head, &[t_var]);
        let tail = p.b.binder(Mark::Many, "tail", tail_ty);
        p.b.declare_ctor(list, "cons", &[head, tail], &[]);

        // Vec = type Vec(T: Type)(xs: List(T)) { }; the indices stand under T.
        let sort = p.b.sort();
        let t = p.b.erased("T", sort);
        let list_head = p.b.type_con(list);
        let t_var = p.b.var(0);
        let xs_ty = p.b.app(list_head, &[t_var]);
        let xs = p.b.erased("xs", xs_ty);
        let vec = p.b.declare_type("Vec", &[t], &[xs]);

        let vec_nil = vec_of_nil(&mut p, vec, nil, u64_ty);
        let body = vec_of_nil(&mut p, vec, nil, u64_ty);
        let sort = p.b.sort();
        let words = p.b.define("Words", sort, body);
        let alias = p.b.global(words);
        Fixture {
            p,
            u64_ty,
            vec_nil,
            alias,
        }
    }

    /// `Vec(u64, nil)`, with the parameter of `nil` written out.
    fn vec_of_nil(
        p: &mut Prelude,
        vec: lus_core::ids::TypeConId,
        nil: lus_core::ids::CtorId,
        u64_ty: TermId,
    ) -> TermId {
        let nil_head = p.b.ctor(nil);
        let nil_term = p.b.app(nil_head, &[u64_ty]);
        let vec_head = p.b.type_con(vec);
        p.b.app(vec_head, &[u64_ty, nil_term])
    }

    /// The value of a closed term of the fixture.
    fn value_of(cx: &Cx, term: TermId) -> Value {
        ok(eval(cx, &Env::empty(), term))
    }

    #[test]
    fn one_type_twice_is_one_key() {
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx();
        let mut keys = TypeKeys::new();
        let first = value_of(&cx, f.u64_ty);
        let second = value_of(&cx, f.u64_ty);
        let a = ok(keys.key(&mut cx, &mut levels, &first));
        let b = ok(keys.key(&mut cx, &mut levels, &second));
        assert_eq!(a, b);
        assert_eq!(a.index(), 0);
        assert_eq!(keys.len(), 1);
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), a), "u64");
    }

    #[test]
    fn a_type_through_an_alias_is_the_same_key() {
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx();
        let mut keys = TypeKeys::new();
        let written = value_of(&cx, f.vec_nil);
        let aliased = value_of(&cx, f.alias);
        let a = ok(keys.key(&mut cx, &mut levels, &written));
        let b = ok(keys.key(&mut cx, &mut levels, &aliased));
        assert_eq!(a, b);
        assert_eq!(keys.len(), 1);
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), a), "Vec(u64, nil)");
    }

    #[test]
    fn different_types_are_different_keys_in_the_order_seen() {
        let mut f = fixture();
        let nat = f.p.nat_ty;
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx();
        let mut keys = TypeKeys::new();
        let nat_value = value_of(&cx, nat);
        let u64_value = value_of(&cx, f.u64_ty);
        let a = ok(keys.key(&mut cx, &mut levels, &u64_value));
        let b = ok(keys.key(&mut cx, &mut levels, &nat_value));
        assert_ne!(a, b);
        assert_eq!((a.index(), b.index()), (0, 1));
        assert!(keys.value(b).is_some());
        assert!(keys.term(a).is_some());
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), b), "Nat");
    }

    #[test]
    fn a_type_with_a_free_variable_is_refused() {
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx();
        let mut keys = TypeKeys::new();
        let free = Value::var(Lvl(0));
        assert_eq!(
            keys.key(&mut cx, &mut levels, &free).err(),
            Some(CoreError::Malformed)
        );
        assert!(keys.is_empty());
    }

    #[test]
    fn a_type_with_an_unsolved_unknown_is_refused() {
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx();
        let mut keys = TypeKeys::new();
        let sort = value_of(&cx, f.u64_ty);
        let meta: MetaId = cx
            .metas_mut()
            .fresh(sort, MetaMode::Erased, Origin::CHECKER);
        let open = Value::Flex(meta, Vec::new());
        assert_eq!(
            keys.key(&mut cx, &mut levels, &open).err(),
            Some(CoreError::Malformed)
        );
        assert!(keys.is_empty());
    }

    #[test]
    fn a_key_of_another_table_has_nothing() {
        let keys = TypeKeys::new();
        let cx = Cx::default();
        assert!(keys.value(TypeKey(3)).is_none());
        assert_eq!(keys.text(&cx, &|_| String::new(), TypeKey(3)), "?");
    }
}
