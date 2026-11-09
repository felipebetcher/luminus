//! The built-in forms of memory (`lang.md` 0 and 2.10), on terms made by hand
//! with `lus_core::testing`: the cell of a local, the address of a field, the
//! cut of the access to a record by field with its mend, and the three
//! readings of a string literal.
//!
//! The fixture is `lus_core::testing::Cells`, a small library that stands
//! for `memory.lus`: `Pointer`, `Part`, `Access`, `Shell`, `Allocation`, `Frozen`, and
//! the reads and the writes as declarations. On top of it stand a few
//! records and a few declarations that only a test needs.
//!
//! A test writes a definition statement by statement, as a block reads: a
//! binding of a call that takes a token names what the call gives, and the
//! type of the binding is the one the core finds for its value. The
//! definition is then counted as any is, with the table of actions worked
//! out first, and the test reads the type of a form, what a form is refused
//! for, and the errors of the count.

use lus_core::check::action::fill_actions;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::{NoPart, NoSize, SizeReason, Splits, no_size, splits};
use lus_core::check::order::Orders;
use lus_core::check::tokens::{Refused, form_type};
use lus_core::check::typing::{Locals, type_of};
use lus_core::check::{CheckCode, CheckError};
use lus_core::class::{self, Class4, class_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Cells, Scope};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::zonk;
use lus_term::check::CheckInfo;
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_term::signature::Visible;
use lus_term::term::{Binder, CELL_ACCESS, CELL_AT, CELL_FRAME, PiClass, SortClass, Term, Written};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- the fixture ---------------------------------------------------------------

/// The library with the records and the declarations of the tests.
struct World {
    c: Cells,
    /// `Point = type { Point(x: u64, y: u64) }`.
    point: TypeConId,
    point_of: CtorId,
    /// `external Block: function (n: u64) -> free Type`, a type that depends on
    /// a number.
    block: GlobalId,
    /// `Slab = type { Slab(capacity: u64, data: Block(capacity)) }`: the type of
    /// `data` names `capacity`.
    slab: TypeConId,
    slab_of: CtorId,
    /// `Buffer = type (n: u64) { Buffer(count: u64, base: Block(n)) }`: the
    /// type of `base` names the parameter, which a cell of a buffer leaves
    /// out.
    buffer: TypeConId,
    buffer_of: CtorId,
    /// `Line = type { Line(from: Point, to: Point) }`: a record of records.
    line: TypeConId,
    /// `Owner = type { Owner(at: Pointer(u64), held: Access(u64, at, .Uninitialized,
    /// 1)) }`: a word and a token that has a part.
    owner: TypeConId,
    /// `external Prophecy: tracked Type`, a token with no part.
    prophecy: GlobalId,
    /// `Seer = type { Seer(n: u64, sight: Prophecy) }`.
    seer: TypeConId,
    /// `Tagged = type { Tagged(item: u64, tag: ghost u64) }`: its second field
    /// is erased.
    tagged: TypeConId,
    /// `external Thread: linear Type`, a resource.
    thread: GlobalId,
    /// `Holder = type { Holder(n: u64, t: Swap) }`, with `Swap = tracked
    /// type { Left; Right; }`: a token of a type of two values.
    swap: TypeConId,
    holder: TypeConId,
    holder_of: CtorId,
    /// `Boxed = type (T: tracked Type) { Boxed(n: u64, t: T) }`: a token of
    /// a type a parameter fills in.
    boxed: TypeConId,
    /// `external halve: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), access: Access(at, content)) -> (left: Access(at,
    /// content, 1/2), right: Access(at, content, 1/2))`.
    halve: GlobalId,
    /// `external discard: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), part: Part, access: Access(at, content, part)) -> Unit`.
    discard: GlobalId,
    /// `external conjure: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), part: Part) -> (access: Access(at, content, part))`. No
    /// library declares it: a test uses it to hold a token no program has.
    conjure: GlobalId,
    /// `external vanish: tracked function (P: tracked Type, token: P) ->
    /// Unit`, which takes any token.
    vanish: GlobalId,
    /// `external peek: function (text: Pointer(Text), bytes: ghost Text, part: Part,
    /// read: Access(text, bytes, part)) -> (read: Access(text, bytes,
    /// part))`, which reads a string.
    peek: GlobalId,
}

/// A telescope written binder by binder, each type under the names of the
/// binders before it.
#[derive(Default)]
struct Sig {
    scope: Scope,
    binders: Vec<Binder>,
}

impl Sig {
    fn bind(&mut self, c: &mut Cells, written: Written, name: &str, ty: TermId) {
        self.binders.push(c.b.written(written, name, ty));
        self.scope.push(name);
    }

    fn var(&self, c: &mut Cells, name: &str) -> TermId {
        self.scope.var(&mut c.b, name)
    }

    /// `T: Type`, `at: Pointer(T)`.
    fn cell(c: &mut Cells) -> Sig {
        let mut sig = Sig::default();
        let sort = c.b.sort();
        sig.bind(c, Written::None, "T", sort);
        let cell = sig.var(c, "T");
        let at = c.ref_of(cell);
        sig.bind(c, Written::None, "at", at);
        sig
    }

    /// `content: Content(T)`.
    fn content(&mut self, c: &mut Cells) {
        let cell = self.var(c, "T");
        let held = c.content_of(cell);
        self.bind(c, Written::None, "content", held);
    }

    /// `Access(T, at, content, part)` over the names in scope.
    fn access(&self, c: &mut Cells, part: TermId) -> TermId {
        let (cell, at, held) = (self.var(c, "T"), self.var(c, "at"), self.var(c, "content"));
        c.access_of(cell, at, held, part)
    }

    /// The function type of the binders up to `params`, to `result`, or to
    /// the tuple of the binders after them.
    fn function(&self, c: &mut Cells, params: usize, result: Option<TermId>) -> TermId {
        let (taken, given) = self.binders.split_at(params);
        let result = match result {
            Some(result) => result,
            None => c.b.tuple_ty(given),
        };
        c.b.pi_of(taken, result, PiClass::Tracked)
    }
}

impl World {
    fn new() -> World {
        let mut c = Cells::new();
        let (u64_ty, str_ty, part_ty, unit_ty) = (c.u64_ty, c.str_ty, c.part_ty, c.unit_ty);

        let point = c.b.declare_type("Point", &[], &[]);
        let x = c.b.written(Written::None, "x", u64_ty);
        let y = c.b.written(Written::None, "y", u64_ty);
        let point_of = c.b.declare_ctor(point, "Point", &[x, y], &[]);

        let n = c.b.written(Written::None, "n", u64_ty);
        let many = c.b.sort_of(SortClass::Many);
        let ty = c.b.pi(&[n], many);
        let block = c.b.declare("Block", ty);
        let slab = c.b.declare_type("Slab", &[], &[]);
        let cap = c.b.written(Written::None, "capacity", u64_ty);
        let under_cap = c.b.var(0);
        let data_ty = c.call(block, &[under_cap]);
        let data = c.b.written(Written::None, "data", data_ty);
        let slab_of = c.b.declare_ctor(slab, "Slab", &[cap, data], &[]);

        let n = c.b.erased("n", u64_ty);
        let buffer = c.b.declare_type("Buffer", &[n], &[]);
        let len = c.b.written(Written::None, "count", u64_ty);
        // Under the parameter and `count`.
        let under_len = c.b.var(1);
        let base_ty = c.call(block, &[under_len]);
        let base = c.b.written(Written::None, "base", base_ty);
        let buffer_of = c.b.declare_ctor(buffer, "Buffer", &[len, base], &[]);

        let line = c.b.declare_type("Line", &[], &[]);
        let point_ty = c.b.type_con(point);
        let from = c.b.written(Written::None, "from", point_ty);
        let to = c.b.written(Written::None, "to", point_ty);
        c.b.declare_ctor(line, "Line", &[from, to], &[]);

        let owner = c.b.declare_type("Owner", &[], &[]);
        let at_ty = c.ref_of(u64_ty);
        let at = c.b.written(Written::None, "at", at_ty);
        let (under_at, empty, one) = (c.b.var(0), c.uninit_of(u64_ty), c.b.whole());
        let held_ty = c.access_of(u64_ty, under_at, empty, one);
        let held = c.b.written(Written::None, "held", held_ty);
        c.b.declare_ctor(owner, "Owner", &[at, held], &[]);

        let tracked = c.b.sort_of(SortClass::Tracked);
        let prophecy = c.b.declare("Prophecy", tracked);
        let seer = c.b.declare_type("Seer", &[], &[]);
        let n = c.b.written(Written::None, "n", u64_ty);
        let sight_ty = c.b.global(prophecy);
        let sight = c.b.written(Written::None, "sight", sight_ty);
        c.b.declare_ctor(seer, "Seer", &[n, sight], &[]);

        let swap = c.b.declare_type_of("Swap", &[], &[], Some(Class::Tracked));
        c.b.declare_ctor(swap, "Left", &[], &[]);
        c.b.declare_ctor(swap, "Right", &[], &[]);
        let swap_ty = c.b.type_con(swap);
        let holder = c.b.declare_type("Holder", &[], &[]);
        let n = c.b.written(Written::None, "n", u64_ty);
        let t = c.b.written(Written::None, "t", swap_ty);
        let holder_of = c.b.declare_ctor(holder, "Holder", &[n, t], &[]);

        let tracked = c.b.sort_of(SortClass::Tracked);
        let param = c.b.erased("T", tracked);
        let boxed = c.b.declare_type("Boxed", &[param], &[]);
        let n = c.b.written(Written::None, "n", u64_ty);
        // Under the parameter and `n`.
        let t_ty = c.b.var(1);
        let t = c.b.written(Written::None, "t", t_ty);
        c.b.declare_ctor(boxed, "Boxed", &[n, t], &[]);

        let tagged = c.b.declare_type("Tagged", &[], &[]);
        let item = c.b.written(Written::None, "item", u64_ty);
        let tag = c.b.written(Written::Ghost, "tag", u64_ty);
        c.b.declare_ctor(tagged, "Tagged", &[item, tag], &[]);

        let one = c.b.sort_of(SortClass::One);
        let thread = c.b.declare("Thread", one);

        let mut sig = Sig::cell(&mut c);
        sig.content(&mut c);
        let whole = c.b.whole();
        let taken = sig.access(&mut c, whole);
        sig.bind(&mut c, Written::None, "access", taken);
        let params = sig.binders.len();
        let half = c.b.part(1, 2);
        let left = sig.access(&mut c, half);
        sig.bind(&mut c, Written::None, "left", left);
        let half = c.b.part(1, 2);
        let right = sig.access(&mut c, half);
        sig.bind(&mut c, Written::None, "right", right);
        let ty = sig.function(&mut c, params, None);
        let halve = c.b.declare("halve", ty);

        let mut sig = Sig::cell(&mut c);
        sig.content(&mut c);
        sig.bind(&mut c, Written::None, "part", part_ty);
        let part = sig.var(&mut c, "part");
        let taken = sig.access(&mut c, part);
        sig.bind(&mut c, Written::None, "access", taken);
        let params = sig.binders.len();
        let ty = sig.function(&mut c, params, Some(unit_ty));
        let discard = c.b.declare("discard", ty);

        let mut sig = Sig::cell(&mut c);
        sig.content(&mut c);
        sig.bind(&mut c, Written::None, "part", part_ty);
        let params = sig.binders.len();
        let part = sig.var(&mut c, "part");
        let given = sig.access(&mut c, part);
        sig.bind(&mut c, Written::None, "access", given);
        let ty = sig.function(&mut c, params, None);
        let conjure = c.b.declare("conjure", ty);

        let mut sig = Sig::default();
        let tracked = c.b.sort_of(SortClass::Tracked);
        sig.bind(&mut c, Written::None, "P", tracked);
        let token = sig.var(&mut c, "P");
        sig.bind(&mut c, Written::None, "token", token);
        let ty = sig.function(&mut c, 2, Some(unit_ty));
        let vanish = c.b.declare("vanish", ty);

        let mut sig = Sig::default();
        let text = c.ref_of(str_ty);
        sig.bind(&mut c, Written::None, "text", text);
        sig.bind(&mut c, Written::Ghost, "bytes", str_ty);
        sig.bind(&mut c, Written::None, "part", part_ty);
        let read = |c: &mut Cells, sig: &Sig| {
            let (text, bytes, part) = (sig.var(c, "text"), sig.var(c, "bytes"), sig.var(c, "part"));
            let held = c.init_of(str_ty, bytes);
            c.access_of(str_ty, text, held, part)
        };
        let taken = read(&mut c, &sig);
        sig.bind(&mut c, Written::None, "read", taken);
        let given = read(&mut c, &sig);
        let given = c.b.written(Written::None, "read", given);
        let result = c.b.tuple_ty(&[given]);
        let ty = c.b.pi(&sig.binders, result);
        let peek = c.b.declare("peek", ty);

        World {
            c,
            point,
            point_of,
            block,
            slab,
            slab_of,
            buffer,
            buffer_of,
            line,
            owner,
            prophecy,
            seer,
            tagged,
            thread,
            swap,
            holder,
            holder_of,
            boxed,
            halve,
            discard,
            conjure,
            vanish,
            peek,
        }
    }

    // ---- terms a test writes often ------------------------------------------------

    fn ty(&mut self, id: TypeConId) -> TermId {
        self.c.b.type_con(id)
    }

    /// `.Point(x, y)`.
    fn point_at(&mut self, x: TermId, y: TermId) -> TermId {
        let head = self.c.b.ctor(self.point_of);
        self.c.b.app(head, &[x, y])
    }

    /// `.Slab(capacity, data)`.
    fn slab_at(&mut self, cap: TermId, data: TermId) -> TermId {
        let head = self.c.b.ctor(self.slab_of);
        self.c.b.app(head, &[cap, data])
    }

    /// `(capacity: ghost u64, self: Block(capacity))`, the type of the cell of `data`: a
    /// some-type, with the field as its value.
    fn data_cell(&mut self) -> TermId {
        let cap = self.c.b.written(Written::Ghost, "capacity", self.c.u64_ty);
        let under_cap = self.c.b.var(0);
        let data_ty = self.c.call(self.block, &[under_cap]);
        let data = self.c.b.written(Written::None, "self", data_ty);
        self.c.b.tuple_ty(&[cap, data])
    }

    /// `(capacity = capacity, data = data)` at the type of the cell of `data`.
    fn data_of(&mut self, cap: TermId, data: TermId) -> TermId {
        let ty = self.data_cell();
        self.c.b.tuple(ty, &[cap, data])
    }

    /// `(n: ghost u64, self: Buffer(n))`: a buffer with its parameter left
    /// out, which is what a cell of a buffer holds.
    fn some_buffer(&mut self) -> TermId {
        let n = self.c.b.written(Written::Ghost, "n", self.c.u64_ty);
        let (head, under_n) = (self.c.b.type_con(self.buffer), self.c.b.var(0));
        let value_ty = self.c.b.app(head, &[under_n]);
        let value = self.c.b.written(Written::None, "self", value_ty);
        self.c.b.tuple_ty(&[n, value])
    }

    /// The access to a cell of `ty` at `at` that holds `value`, at `part`.
    fn holds(&mut self, ty: TermId, at: TermId, value: TermId, part: TermId) -> TermId {
        let held = self.c.init_of(ty, value);
        self.c.access_of(ty, at, held, part)
    }

    // ---- a context for one question ---------------------------------------------

    /// Runs `work` on a context that holds what the builder holds, and puts
    /// it back.
    fn with_cx<R>(&mut self, work: impl FnOnce(&mut Cx, &mut LevelGraph) -> R) -> R {
        let mut levels = self.c.b.level_graph();
        let before = levels.level_count();
        let region = Region::new();
        let mut cx = self.c.b.take_cx(&region);
        let out = work(&mut cx, &mut levels);
        let (store, signature, _) = cx.into_parts();
        self.c.b.store = store;
        self.c.b.signature = signature;
        // A level the question made is one the builder has handed out too.
        for _ in before..levels.level_count() {
            self.c.b.level();
        }
        out
    }

    /// Works out the table of actions and the kind of every global, in the
    /// order they were declared, each a group of its own.
    fn check<'r>(mut self, region: &'r Region) -> Checked<'r> {
        let mut levels = self.c.b.level_graph();
        let mut cx = self.c.b.take_cx(region);
        let mut info = CheckInfo::default();
        let mut errors = Vec::new();
        let no_size =
            |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
        for id in (0..cx.signature().global_count()).map(GlobalId::new) {
            ok(fill_actions(&mut cx, &mut info, &[id]));
            errors.extend(ok(check_group(
                &mut cx,
                &mut levels,
                &mut info,
                &mut Orders::default(),
                &[id],
                &no_size,
            )));
        }
        Checked { cx, errors }
    }
}

/// A world whose tables are worked out.
struct Checked<'r> {
    /// The context, whose signature holds the actions.
    cx: Cx<'r>,
    errors: Vec<(GlobalId, Vec<CheckError>)>,
}

impl Checked<'_> {
    /// The errors of one global.
    fn errors_of(&self, id: GlobalId) -> &[CheckError] {
        match self.errors.iter().find(|(had, _)| *had == id) {
            Some((_, errors)) => errors,
            None => panic!("no such global was checked"),
        }
    }

    /// The global is counted with no error.
    fn accepts(&self, id: GlobalId) {
        let errors = self.errors_of(id);
        assert!(errors.is_empty(), "{errors:#?}");
    }

    /// The one error of one global.
    fn only(&self, id: GlobalId) -> &CheckError {
        match self.errors_of(id) {
            [one] => one,
            other => panic!("expected one error, got {}: {other:#?}", other.len()),
        }
    }

    /// The one error of the global is what that refusal reports.
    fn refuses(&self, id: GlobalId, refused: Refused) {
        let error = self.only(id);
        assert_eq!(error.code, refused.code());
        assert_eq!(error.notes, vec![refused.text()]);
    }
}

// ---- a definition written statement by statement -------------------------------

/// The body of a definition as a block reads: its parameters, then one
/// binding for each statement.
#[derive(Default)]
struct Body {
    scope: Scope,
    /// The type of each name in scope, under the names before it.
    types: Vec<TermId>,
    params: Vec<Binder>,
    /// Each binding: its name, its type and its value.
    lets: Vec<(String, TermId, TermId)>,
}

impl World {
    /// A variable in scope, by its name.
    fn v(&mut self, body: &Body, name: &str) -> TermId {
        body.scope.var(&mut self.c.b, name)
    }

    /// A field of a variable in scope, by its number.
    fn field(&mut self, body: &Body, name: &str, field: u32) -> TermId {
        let base = self.v(body, name);
        self.c.b.proj(base, field, "_")
    }

    /// One more parameter.
    fn param(&mut self, body: &mut Body, written: Written, name: &str, ty: TermId) {
        body.params.push(self.c.b.written(written, name, ty));
        body.scope.push(name);
        body.types.push(ty);
    }

    /// The scope of a body in `locals`, each name a variable.
    fn locals<'r>(cx: &Cx<'r>, body: &Body) -> Locals<'r> {
        let mut locals = Locals::new(cx.region());
        for ty in &body.types {
            let env = *locals.env();
            locals.push_bound(ok(eval(cx, &env, *ty)));
        }
        locals
    }

    /// The type the core finds for a term that stands where the body has
    /// got to, written back as a term of that scope.
    fn type_in(&mut self, body: &Body, term: TermId) -> Result<TermId, CoreError> {
        self.with_cx(|cx, levels| {
            let mut locals = World::locals(cx, body);
            let found = type_of(cx, levels, &mut locals, term)?;
            quote(cx, locals.depth(), &found, QuoteMode::Folded)
        })
    }

    /// One more statement: `name = value;`, with the type the core finds
    /// for the value.
    fn bind(&mut self, body: &mut Body, name: &str, value: TermId) {
        let ty = ok(self.type_in(body, value));
        self.bind_as(body, name, ty, value);
    }

    /// One more statement whose value has no type the core finds: the test
    /// writes it.
    fn bind_as(&mut self, body: &mut Body, name: &str, ty: TermId, value: TermId) {
        body.lets.push((name.to_string(), ty, value));
        body.scope.push(name);
        body.types.push(ty);
    }

    /// The term has that type where the body has got to, by conversion.
    fn has_type(&mut self, body: &Body, term: TermId, expected: TermId) {
        let (same, found) = self.with_cx(|cx, levels| {
            let mut locals = World::locals(cx, body);
            let found = ok(type_of(cx, levels, &mut locals, term));
            let env = *locals.env();
            let expected = ok(eval(cx, &env, expected));
            let at = ConvAt {
                depth: locals.depth(),
                mode: ConvMode::Full,
                origin: Origin::CHECKER,
            };
            let same = ok(convert(cx, levels, at, &found, &expected, &mut NoSolving));
            let found = ok(quote(cx, locals.depth(), &found, QuoteMode::Folded));
            (same.is_equal(), found)
        });
        let (found, expected) = (self.c.b.print(found), self.c.b.print(expected));
        assert!(same, "found `{found}`, expected `{expected}`");
    }

    /// What the form is refused for where the body has got to.
    fn refused(&mut self, body: &Body, term: TermId) -> Refused {
        let judged = self.with_cx(|cx, levels| {
            let mut locals = World::locals(cx, body);
            let Some(Term::Form(id)) = cx.store().term(term) else {
                panic!("the term is no form");
            };
            let Some(form) = cx.store().form(id) else {
                panic!("the store does not hold the form");
            };
            // The type found lives in the context, which ends here.
            ok(form_type(cx, levels, &mut locals, form, 0)).map(|_| ())
        });
        match judged {
            Err(refused) => refused,
            Ok(_) => panic!("the form has a type"),
        }
    }

    /// The type the core finds for a term where the body has got to, as it
    /// is written.
    fn shown_type(&mut self, body: &Body, term: TermId) -> String {
        let found = self.with_cx(|cx, levels| {
            let mut locals = World::locals(cx, body);
            let found = ok(type_of(cx, levels, &mut locals, term));
            ok(quote(cx, locals.depth(), &found, QuoteMode::Folded))
        });
        self.c.b.print(found)
    }

    /// Ends the body with its value and declares the definition, of the
    /// type `function (params) -> result`.
    fn define(&mut self, name: &str, body: Body, result: TermId, value: TermId) -> GlobalId {
        self.define_of(name, body, result, value, PiClass::Computed)
    }

    /// The same, saying how the function has its class.
    fn define_of(
        &mut self,
        name: &str,
        body: Body,
        result: TermId,
        value: TermId,
        class: PiClass,
    ) -> GlobalId {
        let mut term = value;
        for (bound, ty, value) in body.lets.iter().rev() {
            term = self.c.b.let_in(bound, *ty, *value, term);
        }
        let ty = self.c.b.pi_of(&body.params, result, class);
        let lam = self.c.b.lam(&body.params, term);
        self.c.b.define(name, ty, lam)
    }

    /// `(name: tracked ty)`, the type of a result that gives one token back,
    /// and that result.
    fn gives(&mut self, name: &str, ty: TermId, token: TermId) -> TermId {
        let field = self.c.b.written(Written::None, name, ty);
        let result = self.c.b.tuple_ty(&[field]);
        self.c.b.tuple(result, &[token])
    }

    /// The type of a result that gives one token back.
    fn giving(&mut self, name: &str, ty: TermId) -> TermId {
        let field = self.c.b.written(Written::None, name, ty);
        self.c.b.tuple_ty(&[field])
    }
}

// ---- the cell of a local ----------------------------------------------------------

/// `x: u64 = 7; x` with the address of `x` taken: the cell is made, written
/// through its access, read through it and ended.
fn a_local(w: &mut World, body: &mut Body) {
    let u64_ty = w.c.u64_ty;
    let cell = w.c.b.cell_of(u64_ty);
    w.bind(body, "cell", cell);
    // The cell gives its address, its whole access, empty, and its frame
    // mark.
    let at = w.field(body, "cell", CELL_AT);
    let expected = w.c.ref_of(u64_ty);
    w.has_type(body, at, expected);
    let access = w.field(body, "cell", CELL_ACCESS);
    let (at, empty, one) = (
        w.field(body, "cell", CELL_AT),
        w.c.uninit_of(u64_ty),
        w.c.b.whole(),
    );
    let expected = w.c.access_of(u64_ty, at, empty, one);
    w.has_type(body, access, expected);
    let frame = w.field(body, "cell", CELL_FRAME);
    let at = w.field(body, "cell", CELL_AT);
    let expected = w.c.b.frame_ty(at);
    w.has_type(body, frame, expected);
}

/// `wrote = write(u64, cell.at, cell.access, value)`.
fn write_local(w: &mut World, body: &mut Body, value: TermId) {
    let (at, access) = (
        w.field(body, "cell", CELL_AT),
        w.field(body, "cell", CELL_ACCESS),
    );
    let wrote = w.c.call(w.c.write, &[w.c.u64_ty, at, access, value]);
    w.bind(body, "wrote", wrote);
}

/// `name = read(u64, cell.at, .Initialized(value), 1, .Full(value), access)`.
fn read_local(w: &mut World, body: &mut Body, name: &str, value: TermId, access: TermId) {
    let u64_ty = w.c.u64_ty;
    let (at, held, one, full) = (
        w.field(body, "cell", CELL_AT),
        w.c.init_of(u64_ty, value),
        w.c.b.whole(),
        w.c.full_proof(u64_ty, value),
    );
    let read = w.c.call(w.c.read, &[u64_ty, at, held, one, full, access]);
    w.bind(body, name, read);
}

#[test]
fn a_local_with_an_address_is_written_read_and_ended_through_its_access() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    a_local(&mut w, &mut body);
    let seven = w.c.b.u64_lit(7);
    write_local(&mut w, &mut body, seven);
    let access = w.field(&body, "wrote", 0);
    read_local(&mut w, &mut body, "got", seven, access);
    // The end takes the frame mark and the access back, whole: a `u64`
    // needs nothing to die.
    let (frame, access) = (w.field(&body, "cell", CELL_FRAME), w.field(&body, "got", 2));
    let end = w.c.b.end(frame, access);
    w.has_type(&body, end, w.c.unit_ty);
    w.bind(&mut body, "done", end);
    let value = w.field(&body, "got", 0);
    let demo = w.define("demo", body, u64_ty, value);
    let region = Region::new();
    let checked = w.check(&region);
    checked.accepts(demo);
    // A definition that binds a local with an address is an action, though
    // its type takes and gives nothing used once (rule 6 of `lang.md` 1.3).
    assert!(checked.cx.signature().is_action(demo));
}

#[test]
fn a_read_with_an_access_already_used_is_refused() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    a_local(&mut w, &mut body);
    let seven = w.c.b.u64_lit(7);
    write_local(&mut w, &mut body, seven);
    // The access `write` gave is taken by the first read, which gives its
    // own back: the second read names the one that is gone.
    let access = w.field(&body, "wrote", 0);
    read_local(&mut w, &mut body, "first", seven, access);
    let access = w.field(&body, "wrote", 0);
    read_local(&mut w, &mut body, "second", seven, access);
    let (at, held, one, access) = (
        w.field(&body, "cell", CELL_AT),
        w.c.init_of(u64_ty, seven),
        w.c.b.whole(),
        w.field(&body, "first", 2),
    );
    let spare = w.c.call(w.discard, &[u64_ty, at, held, one, access]);
    w.bind(&mut body, "spare", spare);
    let (frame, access) = (
        w.field(&body, "cell", CELL_FRAME),
        w.field(&body, "second", 2),
    );
    let end = w.c.b.end(frame, access);
    w.bind(&mut body, "done", end);
    let value = w.field(&body, "second", 0);
    let twice = w.define("twice", body, u64_ty, value);
    let region = Region::new();
    let checked = w.check(&region);
    let error = checked.only(twice);
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.code.number(), 4001);
}

#[test]
fn the_end_of_a_cell_with_a_part_below_one_is_refused() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    a_local(&mut w, &mut body);
    let (at, empty, access) = (
        w.field(&body, "cell", CELL_AT),
        w.c.uninit_of(u64_ty),
        w.field(&body, "cell", CELL_ACCESS),
    );
    let halves = w.c.call(w.halve, &[u64_ty, at, empty, access]);
    w.bind(&mut body, "halves", halves);
    let (at, empty, half, right) = (
        w.field(&body, "cell", CELL_AT),
        w.c.uninit_of(u64_ty),
        w.c.b.part(1, 2),
        w.field(&body, "halves", 1),
    );
    let spare = w.c.call(w.discard, &[u64_ty, at, empty, half, right]);
    w.bind(&mut body, "spare", spare);
    let (frame, left) = (
        w.field(&body, "cell", CELL_FRAME),
        w.field(&body, "halves", 0),
    );
    let end = w.c.b.end(frame, left);
    assert_eq!(w.refused(&body, end), Refused::NotWhole);
    w.bind_as(&mut body, "done", w.c.unit_ty, end);
    let seven = w.c.b.u64_lit(7);
    let half = w.define("half", body, u64_ty, seven);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(half, Refused::NotWhole);
    assert_eq!(checked.only(half).code.number(), 4019);
}

#[test]
fn the_end_of_a_cell_that_holds_a_value_used_once_is_refused() {
    let mut w = World::new();
    let thread_ty = w.c.b.global(w.thread);
    let mut body = Body::default();
    w.param(&mut body, Written::None, "worker", thread_ty);
    let cell = w.c.b.cell_of(thread_ty);
    w.bind(&mut body, "cell", cell);
    let (at, access, worker) = (
        w.field(&body, "cell", CELL_AT),
        w.field(&body, "cell", CELL_ACCESS),
        w.v(&body, "worker"),
    );
    let wrote = w.c.call(w.c.write, &[thread_ty, at, access, worker]);
    w.bind(&mut body, "wrote", wrote);
    // The cell is whole and full of a `Thread`: ending it would drop one.
    let (frame, access) = (
        w.field(&body, "cell", CELL_FRAME),
        w.field(&body, "wrote", 0),
    );
    let end = w.c.b.end(frame, access);
    assert_eq!(w.refused(&body, end), Refused::CannotDie);
    w.bind_as(&mut body, "done", w.c.unit_ty, end);
    let seven = w.c.b.u64_lit(7);
    let drops = w.define("drops", body, w.c.u64_ty, seven);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(drops, Refused::CannotDie);
    assert_eq!(checked.only(drops).code.number(), 4006);
}

#[test]
fn a_cell_that_was_moved_out_of_ends_empty() {
    let mut w = World::new();
    let thread_ty = w.c.b.global(w.thread);
    let mut body = Body::default();
    w.param(&mut body, Written::None, "worker", thread_ty);
    let cell = w.c.b.cell_of(thread_ty);
    w.bind(&mut body, "cell", cell);
    let (at, access, worker) = (
        w.field(&body, "cell", CELL_AT),
        w.field(&body, "cell", CELL_ACCESS),
        w.v(&body, "worker"),
    );
    let wrote = w.c.call(w.c.write, &[thread_ty, at, access, worker]);
    w.bind(&mut body, "wrote", wrote);
    let worker = w.v(&body, "worker");
    let (at, held, full, access) = (
        w.field(&body, "cell", CELL_AT),
        w.c.init_of(thread_ty, worker),
        w.c.full_proof(thread_ty, worker),
        w.field(&body, "wrote", 0),
    );
    let moved = w.c.call(w.c.move_out, &[thread_ty, at, held, full, access]);
    w.bind(&mut body, "moved", moved);
    let (frame, access) = (
        w.field(&body, "cell", CELL_FRAME),
        w.field(&body, "moved", 2),
    );
    let end = w.c.b.end(frame, access);
    w.bind(&mut body, "done", end);
    let value = w.field(&body, "moved", 0);
    let through = w.define("through", body, thread_ty, value);
    let region = Region::new();
    w.check(&region).accepts(through);
}

/// A definition that makes a cell and gets rid of its access with no end,
/// with one more statement written by the test.
fn with_no_end<'r>(
    region: &'r Region,
    mut w: World,
    statement: impl FnOnce(&mut World, &mut Body),
) -> (Checked<'r>, GlobalId) {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    a_local(&mut w, &mut body);
    statement(&mut w, &mut body);
    let seven = w.c.b.u64_lit(7);
    let made = w.define("made", body, u64_ty, seven);
    (w.check(region), made)
}

/// `spare = discard(u64, cell.at, .Uninitialized, 1, cell.access)`.
fn discard_local(w: &mut World, body: &mut Body) {
    let u64_ty = w.c.u64_ty;
    let (at, empty, one, access) = (
        w.field(body, "cell", CELL_AT),
        w.c.uninit_of(u64_ty),
        w.c.b.whole(),
        w.field(body, "cell", CELL_ACCESS),
    );
    let spare = w.c.call(w.discard, &[u64_ty, at, empty, one, access]);
    w.bind(body, "spare", spare);
}

#[test]
fn a_frame_mark_that_is_dropped_is_refused() {
    let region = Region::new();
    let (checked, made) = with_no_end(&region, World::new(), discard_local);
    let error = checked.only(made);
    assert_eq!(error.code, CheckCode::Usage);
    assert!(error.notes.is_empty());
}

#[test]
fn a_frame_mark_used_anywhere_but_the_end_is_refused() {
    let region = Region::new();
    let (checked, made) = with_no_end(&region, World::new(), |w, body| {
        discard_local(w, body);
        // Any other taker of a token is no end of the cell.
        let at = w.field(body, "cell", CELL_AT);
        let (mark_ty, frame) = (w.c.b.frame_ty(at), w.field(body, "cell", CELL_FRAME));
        let gone = w.c.call(w.vanish, &[mark_ty, frame]);
        w.bind(body, "gone", gone);
    });
    let error = checked.only(made);
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.notes.len(), 1);
    assert!(error.notes.iter().any(|note| note.contains("frame mark")));
}

#[test]
fn what_a_cell_gives_is_used_by_its_fields_only() {
    let region = Region::new();
    let (checked, made) = with_no_end(&region, World::new(), |w, body| {
        // `other = cell;` would carry the frame mark where no end is.
        let whole = w.v(body, "cell");
        w.bind(body, "other", whole);
    });
    let errors = checked.errors_of(made);
    assert!(
        errors.iter().any(|error| error
            .notes
            .iter()
            .any(|note| note.contains("by its fields"))),
        "{errors:#?}"
    );
}

#[test]
fn a_frame_mark_used_twice_is_refused() {
    let region = Region::new();
    let (checked, made) = with_no_end(&region, World::new(), |w, body| {
        let u64_ty = w.c.u64_ty;
        let (frame, access) = (
            w.field(body, "cell", CELL_FRAME),
            w.field(body, "cell", CELL_ACCESS),
        );
        let end = w.c.b.end(frame, access);
        w.bind(body, "done", end);
        // A second access to the same cell, which no program holds, ended
        // with the same mark.
        let (at, empty, one) = (
            w.field(body, "cell", CELL_AT),
            w.c.uninit_of(u64_ty),
            w.c.b.whole(),
        );
        let again = w.c.call(w.conjure, &[u64_ty, at, empty, one]);
        w.bind(body, "again", again);
        let (frame, access) = (w.field(body, "cell", CELL_FRAME), w.field(body, "again", 0));
        let end = w.c.b.end(frame, access);
        w.bind(body, "twice", end);
    });
    let error = checked.only(made);
    assert_eq!(error.code, CheckCode::Usage);
    assert!(error.notes.is_empty());
}

#[test]
fn the_cell_of_a_local_stands_as_the_value_of_a_binding_only() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    // `function () { cell(u64) }`: what the cell gives would have no scope
    // to end in.
    let cell = w.c.b.cell_of(u64_ty);
    let bare = w.define("bare", Body::default(), w.c.unit_ty, cell);
    let mut levels = w.c.b.level_graph();
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let mut info = CheckInfo::default();
    let no_size =
        |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
    for id in (0..bare.index()).map(GlobalId::new) {
        ok(fill_actions(&mut cx, &mut info, &[id]));
        ok(check_group(
            &mut cx,
            &mut levels,
            &mut info,
            &mut Orders::default(),
            &[id],
            &no_size,
        ));
    }
    ok(fill_actions(&mut cx, &mut info, &[bare]));
    let counted = check_group(
        &mut cx,
        &mut levels,
        &mut info,
        &mut Orders::default(),
        &[bare],
        &no_size,
    );
    assert_eq!(counted.err(), Some(CoreError::Malformed));
}

#[test]
fn a_cell_of_a_type_that_is_not_in_the_program_is_refused() {
    let mut w = World::new();
    let body = Body::default();
    let token = w.c.b.global(w.prophecy);
    let cell = w.c.b.cell_of(token);
    assert_eq!(w.refused(&body, cell), Refused::NotInProgram);
}

// ---- the address of a field ---------------------------------------------------------

#[test]
fn the_address_of_a_field_is_a_ref_of_the_type_of_its_cell() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    let (point, slab) = (w.ty(w.point), w.ty(w.slab));
    let (point_at, slab_at) = (w.c.ref_of(point), w.c.ref_of(slab));
    w.param(&mut body, Written::None, "p", point_at);
    w.param(&mut body, Written::None, "s", slab_at);
    let p = w.v(&body, "p");
    let y = w.c.b.field_ref(p, 1, "y");
    let expected = w.c.ref_of(u64_ty);
    w.has_type(&body, y, expected);
    // The type of `data` names `capacity`, so its cell takes a block of any
    // length: the type of the cell leaves `capacity` out.
    let s = w.v(&body, "s");
    let data = w.c.b.field_ref(s, 1, "data");
    let cell = w.data_cell();
    let expected = w.c.ref_of(cell);
    w.has_type(&body, data, expected);
    let shown = w.c.b.lam(&body.params, y);
    assert!(w.c.b.print(shown).contains("{ p.y.pointer; }"));
    let p = w.v(&body, "p");
    let x = w.c.b.field_ref(p, 0, "x");
    let fields = w.define("fields", body, expected, data);
    // Two addresses of one field are one address, and two fields are two.
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let env = Env::empty()
        .push(&region, Value::var(Lvl(0)))
        .push(&region, Value::var(Lvl(1)));
    fn same<'r>(
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        env: &Env<'r>,
        one: TermId,
        other: TermId,
    ) -> bool {
        let (one, other) = (ok(eval(cx, env, one)), ok(eval(cx, env, other)));
        let at = ConvAt {
            depth: Lvl(2),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(cx, levels, at, &one, &other, &mut NoSolving)).is_equal()
    }
    assert!(same(&mut cx, &mut levels, &env, y, y));
    assert!(!same(&mut cx, &mut levels, &env, x, y));
    assert!(!same(&mut cx, &mut levels, &env, y, data));
    // Written back, the address is the term it was, and it holds no
    // unknown for `zonk` to write out.
    let value = ok(eval(&cx, &env, y));
    let back = ok(quote(&mut cx, Lvl(2), &value, QuoteMode::Folded));
    assert!(same(&mut cx, &mut levels, &env, back, y));
    assert_eq!(ok(zonk(&mut cx, Lvl(2), y)), y);
    let _ = fields;
}

#[test]
fn the_address_of_a_field_that_is_not_in_the_program_is_refused() {
    let mut w = World::new();
    let mut body = Body::default();
    let (tagged, owner) = (w.ty(w.tagged), w.ty(w.owner));
    let (tagged_at, owner_at) = (w.c.ref_of(tagged), w.c.ref_of(owner));
    w.param(&mut body, Written::None, "t", tagged_at);
    w.param(&mut body, Written::None, "o", owner_at);
    // An erased field is kept by the shell, and a token is no bytes:
    // neither occupies a cell.
    let o = w.v(&body, "o");
    let held = w.c.b.field_ref(o, 1, "held");
    assert_eq!(w.refused(&body, held), Refused::NoCell(1));
    let t = w.v(&body, "t");
    let tag = w.c.b.field_ref(t, 1, "tag");
    assert_eq!(w.refused(&body, tag), Refused::NoCell(1));
    let result = w.c.ref_of(w.c.u64_ty);
    let erased = w.define("erased", body, result, tag);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(erased, Refused::NoCell(1));
    assert_eq!(checked.only(erased).code.number(), 2038);
}

// ---- the cut and the mend -----------------------------------------------------------

/// `p: Pointer(Point)`, `old: ghost Point` and `access: Access(Point, p,
/// .Initialized(old), part)`.
fn a_point(w: &mut World, body: &mut Body, part: TermId) {
    let point = w.ty(w.point);
    let at = w.c.ref_of(point);
    w.param(body, Written::None, "p", at);
    w.param(body, Written::Ghost, "old", point);
    let (p, old) = (w.v(body, "p"), w.v(body, "old"));
    let access = w.holds(point, p, old, part);
    w.param(body, Written::None, "access", access);
}

/// `pieces = cut(access)`, with what the cut of a point gives checked: the
/// shell, and the access to each field at the address of the field, holding
/// the field of the content.
fn cut_point(w: &mut World, body: &mut Body, part: fn(&mut World) -> TermId) {
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let access = w.v(body, "access");
    let cut = w.c.b.cut(access);
    w.bind(body, "pieces", cut);
    let (p, old, part_term) = (w.v(body, "p"), w.v(body, "old"), part(w));
    let held = w.c.init_of(point, old);
    let none = w.c.taken(&[]);
    let expected = w.c.shell_of(point, p, held, part_term, none);
    let shell = w.field(body, "pieces", 2);
    w.has_type(body, shell, expected);
    for (field, name) in [(0, "x"), (1, "y")] {
        let (p, old, part_term) = (w.v(body, "p"), w.v(body, "old"), part(w));
        let at = w.c.b.field_ref(p, field, name);
        let value = w.c.b.proj(old, field, name);
        let expected = w.holds(u64_ty, at, value, part_term);
        let piece = w.field(body, "pieces", field);
        w.has_type(body, piece, expected);
    }
}

#[test]
fn a_record_is_cut_one_field_is_written_and_it_is_mended_to_the_new_constructor() {
    let mut w = World::new();
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let mut body = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut body, one);
    // -> (access: Access(p, .Point(9, old.y)))
    let after = |w: &mut World, body: &Body| {
        let (nine, old) = (w.c.b.u64_lit(9), w.v(body, "old"));
        let y = w.c.b.proj(old, 1, "y");
        w.point_at(nine, y)
    };
    let (p, moved, one) = (w.v(&body, "p"), after(&mut w, &body), w.c.b.whole());
    let given = w.holds(point, p, moved, one);
    let result = w.giving("access", given);
    cut_point(&mut w, &mut body, |w| w.c.b.whole());
    // mut p.x = 9;
    let (p, old) = (w.v(&body, "p"), w.v(&body, "old"));
    let (at, x) = (w.c.b.field_ref(p, 0, "x"), w.c.b.proj(old, 0, "x"));
    let (held, piece, nine) = (
        w.c.init_of(u64_ty, x),
        w.field(&body, "pieces", 0),
        w.c.b.u64_lit(9),
    );
    // Over a content of class `free` a write is `forget` then `write`
    // (`lang.md` 2.10).
    let forgot = w.c.call(w.c.forget, &[u64_ty, at, held, piece]);
    w.bind(&mut body, "forgot", forgot);
    let (p, access) = (w.v(&body, "p"), w.field(&body, "forgot", 0));
    let at = w.c.b.field_ref(p, 0, "x");
    let wrote = w.c.call(w.c.write, &[u64_ty, at, access, nine]);
    w.bind(&mut body, "wrote", wrote);
    // The whole is the constructor applied to the fields as they are.
    let moved = after(&mut w, &body);
    let (content, shell, x, y) = (
        w.c.init_of(point, moved),
        w.field(&body, "pieces", 2),
        w.field(&body, "wrote", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    let (p, moved, one) = (w.v(&body, "p"), after(&mut w, &body), w.c.b.whole());
    let expected = w.holds(point, p, moved, one);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let (p, moved, one, whole) = (
        w.v(&body, "p"),
        after(&mut w, &body),
        w.c.b.whole(),
        w.v(&body, "whole"),
    );
    let given = w.holds(point, p, moved, one);
    let value = w.gives("access", given, whole);
    let move_right = w.define("move_right", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(move_right);
}

/// A point is cut and mended with nothing written, at that part: the mend
/// gives back the content of the shell.
fn cut_and_mended_as_it_was(part: fn(&mut World) -> TermId) {
    let (w, peek) = peek_x(part);
    let region = Region::new();
    w.check(&region).accepts(peek);
}

/// `peek_x`, which cuts the access to a `Point`, reads `p.x` and mends the
/// access as it was, in a world of its own.
fn peek_x(part: fn(&mut World) -> TermId) -> (World, GlobalId) {
    let mut w = World::new();
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let mut body = Body::default();
    let at_part = part(&mut w);
    a_point(&mut w, &mut body, at_part);
    let (p, old, at_part) = (w.v(&body, "p"), w.v(&body, "old"), part(&mut w));
    let given = w.holds(point, p, old, at_part);
    let result = w.giving("access", given);
    cut_point(&mut w, &mut body, part);
    // total = p.x: any part reads, and the access comes back as it was.
    let (p, old) = (w.v(&body, "p"), w.v(&body, "old"));
    let (at, x) = (w.c.b.field_ref(p, 0, "x"), w.c.b.proj(old, 0, "x"));
    let (held, at_part, full, piece) = (
        w.c.init_of(u64_ty, x),
        part(&mut w),
        w.c.full_proof(u64_ty, x),
        w.field(&body, "pieces", 0),
    );
    let read =
        w.c.call(w.c.read, &[u64_ty, at, held, at_part, full, piece]);
    w.bind(&mut body, "got", read);
    let old = w.v(&body, "old");
    let (content, shell, x, y) = (
        w.c.init_of(point, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "got", 2),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    let (p, old, at_part) = (w.v(&body, "p"), w.v(&body, "old"), part(&mut w));
    let expected = w.holds(point, p, old, at_part);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let (p, old, at_part, whole) = (
        w.v(&body, "p"),
        w.v(&body, "old"),
        part(&mut w),
        w.v(&body, "whole"),
    );
    let given = w.holds(point, p, old, at_part);
    let value = w.gives("access", given, whole);
    let peek = w.define("peek_x", body, result, value);
    (w, peek)
}

/// A record is cut and mended only where its constructor is visible
/// (`lang.md` 2.9 and 2.10): `peek_x` of module 1 does not see the
/// constructor of a `Point` that only module 0 sees, so neither its cut nor
/// its mend stands, and module 0 does.
#[test]
fn a_record_whose_constructor_is_not_visible_is_not_cut() {
    let (mut w, peek) = peek_x(|w| w.c.b.whole());
    let point_of = w.point_of;
    ok(w.c
        .b
        .signature
        .set_ctor_visible(point_of, Visible::Module(0)));
    ok(w.c.b.signature.set_module(peek, 1));
    // The cut and the mend are each refused.
    let region = Region::new();
    let checked = w.check(&region);
    let errors = checked.errors_of(peek);
    assert_eq!(errors.len(), 2, "{errors:#?}");
    for error in errors {
        assert_eq!(error.code, Refused::NotVisible.code());
        assert_eq!(error.notes, vec![Refused::NotVisible.text()]);
    }
    let (mut w, peek) = peek_x(|w| w.c.b.whole());
    let point_of = w.point_of;
    ok(w.c
        .b
        .signature
        .set_ctor_visible(point_of, Visible::Module(0)));
    ok(w.c.b.signature.set_module(peek, 0));
    let region = Region::new();
    w.check(&region).accepts(peek);
}

#[test]
fn a_record_cut_and_mended_with_nothing_written_holds_what_its_shell_has() {
    cut_and_mended_as_it_was(|w| w.c.b.whole());
}

#[test]
fn a_record_is_cut_and_mended_as_it_was_at_any_part() {
    cut_and_mended_as_it_was(|w| w.c.b.part(1, 2));
    // A part is a number: `2/4` is `1/2`.
    cut_and_mended_as_it_was(|w| w.c.b.part(2, 4));
}

/// A point at part 1/2 with `pieces` its cut, and `fresh`, an access to the
/// cell of `x` at that part that holds 9, which no program holds.
fn half_a_point_with_another_x(w: &mut World, body: &mut Body) {
    let u64_ty = w.c.u64_ty;
    let half = w.c.b.part(1, 2);
    a_point(w, body, half);
    cut_point(w, body, |w| w.c.b.part(1, 2));
    let (p, nine, half) = (w.v(body, "p"), w.c.b.u64_lit(9), w.c.b.part(1, 2));
    let (at, held) = (w.c.b.field_ref(p, 0, "x"), w.c.init_of(u64_ty, nine));
    let fresh = w.c.call(w.conjure, &[u64_ty, at, held, half]);
    w.bind(body, "fresh", fresh);
    let (p, old, half) = (w.v(body, "p"), w.v(body, "old"), w.c.b.part(1, 2));
    let (at, x) = (w.c.b.field_ref(p, 0, "x"), w.c.b.proj(old, 0, "x"));
    let (held, piece) = (w.c.init_of(u64_ty, x), w.field(body, "pieces", 0));
    let spare = w.c.call(w.discard, &[u64_ty, at, held, half, piece]);
    w.bind(body, "spare", spare);
}

/// Ends a body that mends a point with a mend that is refused, and gives
/// what the count says of it.
fn refused_mend(mut w: World, mut body: Body, mend: TermId, refused: Refused) {
    let point = w.ty(w.point);
    assert_eq!(w.refused(&body, mend), refused);
    let (p, old, half) = (w.v(&body, "p"), w.v(&body, "old"), w.c.b.part(1, 2));
    let given = w.holds(point, p, old, half);
    w.bind_as(&mut body, "whole", given, mend);
    // The result is written under the parameters alone.
    let mut params = Body::default();
    let half = w.c.b.part(1, 2);
    a_point(&mut w, &mut params, half);
    let (p, old, half) = (w.v(&params, "p"), w.v(&params, "old"), w.c.b.part(1, 2));
    let given = w.holds(point, p, old, half);
    let result = w.giving("access", given);
    let (p, old, half, whole) = (
        w.v(&body, "p"),
        w.v(&body, "old"),
        w.c.b.part(1, 2),
        w.v(&body, "whole"),
    );
    let given = w.holds(point, p, old, half);
    let value = w.gives("access", given, whole);
    let mended = w.define("mended", body, result, value);
    let region = Region::new();
    w.check(&region).refuses(mended, refused);
}

#[test]
fn a_mend_below_part_one_to_another_content_than_the_shell_has_is_refused() {
    let mut w = World::new();
    let point = w.ty(w.point);
    let mut body = Body::default();
    half_a_point_with_another_x(&mut w, &mut body);
    // The fields are those of `.Point(9, old.y)`, and the shell is that of
    // `old`: only the whole access chooses the content again.
    let (nine, old) = (w.c.b.u64_lit(9), w.v(&body, "old"));
    let y = w.c.b.proj(old, 1, "y");
    let moved = w.point_at(nine, y);
    let (content, shell, x, y) = (
        w.c.init_of(point, moved),
        w.field(&body, "pieces", 2),
        w.field(&body, "fresh", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    refused_mend(w, body, mend, Refused::NotWhole);
}

#[test]
fn a_mend_with_a_field_that_holds_another_content_is_refused() {
    let mut w = World::new();
    let point = w.ty(w.point);
    let mut body = Body::default();
    half_a_point_with_another_x(&mut w, &mut body);
    // The content is the one of the shell, and the cell of `x` holds 9.
    let old = w.v(&body, "old");
    let (content, shell, x, y) = (
        w.c.init_of(point, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "fresh", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    refused_mend(w, body, mend, Refused::AnotherContent(0));
}

#[test]
fn a_mend_with_a_field_at_another_part_than_the_shell_is_refused() {
    let mut w = World::new();
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let mut body = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut body, one);
    cut_point(&mut w, &mut body, |w| w.c.b.whole());
    // The access to `x` is split, and one half stands for the field.
    let (p, old) = (w.v(&body, "p"), w.v(&body, "old"));
    let (at, x) = (w.c.b.field_ref(p, 0, "x"), w.c.b.proj(old, 0, "x"));
    let (held, piece) = (w.c.init_of(u64_ty, x), w.field(&body, "pieces", 0));
    let halves = w.c.call(w.halve, &[u64_ty, at, held, piece]);
    w.bind(&mut body, "halves", halves);
    let (p, old, half) = (w.v(&body, "p"), w.v(&body, "old"), w.c.b.part(1, 2));
    let (at, x) = (w.c.b.field_ref(p, 0, "x"), w.c.b.proj(old, 0, "x"));
    let (held, right) = (w.c.init_of(u64_ty, x), w.field(&body, "halves", 1));
    let spare = w.c.call(w.discard, &[u64_ty, at, held, half, right]);
    w.bind(&mut body, "spare", spare);
    let old = w.v(&body, "old");
    let (content, shell, x, y) = (
        w.c.init_of(point, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "halves", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    assert_eq!(w.refused(&body, mend), Refused::AnotherPart(0));
    let (p, old, one) = (w.v(&body, "p"), w.v(&body, "old"), w.c.b.whole());
    let given = w.holds(point, p, old, one);
    w.bind_as(&mut body, "whole", given, mend);
    let mut params = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut params, one);
    let (p, old, one) = (w.v(&params, "p"), w.v(&params, "old"), w.c.b.whole());
    let given = w.holds(point, p, old, one);
    let result = w.giving("access", given);
    let (p, old, one, whole) = (
        w.v(&body, "p"),
        w.v(&body, "old"),
        w.c.b.whole(),
        w.v(&body, "whole"),
    );
    let given = w.holds(point, p, old, one);
    let value = w.gives("access", given, whole);
    let uneven = w.define("uneven", body, result, value);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(uneven, Refused::AnotherPart(0));
    assert_eq!(checked.only(uneven).code.number(), 4019);
}

/// `s: Pointer(Slab)`, `old: ghost Slab`, `access: Access(Slab, s, .Initialized(old), 1)`,
/// `wide: u64` and `fresh: Block(wide)`, with `pieces` the cut of the access
/// and both cells written: `capacity` with `wide`, and `data` with `fresh` beside
/// the length `told`.
fn a_slab_grown(w: &mut World, body: &mut Body, told: fn(&mut World, &Body) -> TermId) {
    let (u64_ty, slab) = (w.c.u64_ty, w.ty(w.slab));
    let at = w.c.ref_of(slab);
    w.param(body, Written::None, "s", at);
    w.param(body, Written::Ghost, "old", slab);
    let (s, old, one) = (w.v(body, "s"), w.v(body, "old"), w.c.b.whole());
    let access = w.holds(slab, s, old, one);
    w.param(body, Written::None, "access", access);
    w.param(body, Written::None, "wide", u64_ty);
    let wide = w.v(body, "wide");
    let fresh = w.c.call(w.block, &[wide]);
    w.param(body, Written::None, "fresh", fresh);
    let access = w.v(body, "access");
    let cut = w.c.b.cut(access);
    w.bind(body, "pieces", cut);
    // The cell of `data` holds the block beside the length its type
    // names.
    let (s, old, one) = (w.v(body, "s"), w.v(body, "old"), w.c.b.whole());
    let (cap, data) = (w.c.b.proj(old, 0, "capacity"), w.c.b.proj(old, 1, "data"));
    let (at, cell, both) = (
        w.c.b.field_ref(s, 1, "data"),
        w.data_cell(),
        w.data_of(cap, data),
    );
    let expected = w.holds(cell, at, both, one);
    let piece = w.field(body, "pieces", 1);
    w.has_type(body, piece, expected);
    // mut s.cap = wide;
    let (s, old) = (w.v(body, "s"), w.v(body, "old"));
    let (at, cap) = (
        w.c.b.field_ref(s, 0, "capacity"),
        w.c.b.proj(old, 0, "capacity"),
    );
    let (held, piece) = (w.c.init_of(u64_ty, cap), w.field(body, "pieces", 0));
    // Over a content of class `free` a write is `forget` then `write`
    // (`lang.md` 2.10).
    let forgot = w.c.call(w.c.forget, &[u64_ty, at, held, piece]);
    w.bind(body, "uncapped", forgot);
    let (s, access, wide) = (
        w.v(body, "s"),
        w.field(body, "uncapped", 0),
        w.v(body, "wide"),
    );
    let at = w.c.b.field_ref(s, 0, "capacity");
    let wrote = w.c.call(w.c.write, &[u64_ty, at, access, wide]);
    w.bind(body, "capped", wrote);
    // mut s.data = fresh;
    let (s, old) = (w.v(body, "s"), w.v(body, "old"));
    let (cap, data) = (w.c.b.proj(old, 0, "capacity"), w.c.b.proj(old, 1, "data"));
    let (at, cell, both, piece) = (
        w.c.b.field_ref(s, 1, "data"),
        w.data_cell(),
        w.data_of(cap, data),
        w.field(body, "pieces", 1),
    );
    let held = w.c.init_of(cell, both);
    let forgot = w.c.call(w.c.forget, &[cell, at, held, piece]);
    w.bind(body, "emptied", forgot);
    let (s, access) = (w.v(body, "s"), w.field(body, "emptied", 0));
    let at = w.c.b.field_ref(s, 1, "data");
    let (length, fresh) = (told(w, body), w.v(body, "fresh"));
    let value = w.data_of(length, fresh);
    let wrote = w.c.call(w.c.write, &[cell, at, access, value]);
    w.bind(body, "filled", wrote);
}

/// `Access(Slab, s, .Initialized(.Slab(wide, fresh)), 1)`.
fn grown(w: &mut World, body: &Body) -> TermId {
    let slab = w.ty(w.slab);
    let (s, wide, fresh, one) = (
        w.v(body, "s"),
        w.v(body, "wide"),
        w.v(body, "fresh"),
        w.c.b.whole(),
    );
    let after = w.slab_at(wide, fresh);
    w.holds(slab, s, after, one)
}

/// The mend of the slab to `.Slab(wide, fresh)`.
fn mend_slab(w: &mut World, body: &Body) -> TermId {
    let slab = w.ty(w.slab);
    let (wide, fresh) = (w.v(body, "wide"), w.v(body, "fresh"));
    let after = w.slab_at(wide, fresh);
    let (content, shell, cap, data) = (
        w.c.init_of(slab, after),
        w.field(body, "pieces", 2),
        w.field(body, "capped", 0),
        w.field(body, "filled", 0),
    );
    w.c.b.mend(content, shell, &[cap, data])
}

/// The result of a function that gives the grown slab back, written under
/// its parameters.
fn grown_result(w: &mut World) -> TermId {
    let (u64_ty, slab) = (w.c.u64_ty, w.ty(w.slab));
    let mut params = Body::default();
    let at = w.c.ref_of(slab);
    w.param(&mut params, Written::None, "s", at);
    w.param(&mut params, Written::Ghost, "old", slab);
    let unit = w.c.unit_ty;
    w.param(&mut params, Written::None, "access", unit);
    w.param(&mut params, Written::None, "wide", u64_ty);
    w.param(&mut params, Written::None, "fresh", unit);
    let given = grown(w, &params);
    w.giving("access", given)
}

#[test]
fn a_field_whose_type_names_another_is_written_and_the_mend_checks_them_together() {
    let mut w = World::new();
    let mut body = Body::default();
    a_slab_grown(&mut w, &mut body, |w, body| w.v(body, "wide"));
    let mend = mend_slab(&mut w, &body);
    let expected = grown(&mut w, &body);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let result = grown_result(&mut w);
    let (given, whole) = (grown(&mut w, &body), w.v(&body, "whole"));
    let value = w.gives("access", given, whole);
    let grow = w.define("grow", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(grow);
}

#[test]
fn a_mend_whose_fields_do_not_check_against_each_other_is_refused() {
    let mut w = World::new();
    let mut body = Body::default();
    // The cell of `data` was written with a block of the old length: it
    // holds `(capacity = old.capacity, data = ..)`, and the cell of `capacity` holds
    // `wide`.
    a_slab_grown(&mut w, &mut body, |w, body| {
        let old = w.v(body, "old");
        w.c.b.proj(old, 0, "capacity")
    });
    let mend = mend_slab(&mut w, &body);
    assert_eq!(w.refused(&body, mend), Refused::AnotherContent(1));
    let given = grown(&mut w, &body);
    w.bind_as(&mut body, "whole", given, mend);
    let result = grown_result(&mut w);
    let (given, whole) = (grown(&mut w, &body), w.v(&body, "whole"));
    let value = w.gives("access", given, whole);
    let grow = w.define("grow", body, result, value);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(grow, Refused::AnotherContent(1));
    assert_eq!(checked.only(grow).code.number(), 3002);
}

#[test]
fn the_fields_of_a_cell_whose_type_leaves_a_parameter_out_are_those_of_its_value() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    // b: Pointer(Buffer), held: ghost Buffer, access: Access(b, held), with the
    // parameter `n` of `Buffer` left out of all three.
    let some = w.some_buffer();
    let at = w.c.ref_of(some);
    w.param(&mut body, Written::None, "b", at);
    w.param(&mut body, Written::Ghost, "held", some);
    let (b, held, one) = (w.v(&body, "b"), w.v(&body, "held"), w.c.b.whole());
    let access = w.holds(some, b, held, one);
    w.param(&mut body, Written::None, "access", access);
    // A block of the length the buffer has, which the cell of `base` takes.
    let block_at_n = |w: &mut World, body: &Body| {
        let held = w.v(body, "held");
        let n = w.c.b.proj(held, 0, "n");
        w.c.call(w.block, &[n])
    };
    let fresh = block_at_n(&mut w, &body);
    w.param(&mut body, Written::None, "fresh", fresh);
    // The buffer the cell holds once `base` is written: the same `n`.
    let after = |w: &mut World, body: &Body| {
        let some = w.some_buffer();
        let (held, fresh) = (w.v(body, "held"), w.v(body, "fresh"));
        let n = w.c.b.proj(held, 0, "n");
        let value = w.c.b.proj(held, 1, "self");
        let len = w.c.b.proj(value, 0, "count");
        let head = w.c.b.ctor(w.buffer_of);
        let n_again = {
            let held = w.v(body, "held");
            w.c.b.proj(held, 0, "n")
        };
        let made = w.c.b.app(head, &[n, len, fresh]);
        w.c.b.tuple(some, &[n_again, made])
    };
    let (b, changed, one) = (w.v(&body, "b"), after(&mut w, &body), w.c.b.whole());
    let given = w.holds(some, b, changed, one);
    let result = w.giving("access", given);
    // The fields are `count` and `base`, at their addresses in the cell.
    let b = w.v(&body, "b");
    let len_at = w.c.b.field_ref(b, 0, "count");
    let expected = w.c.ref_of(u64_ty);
    w.has_type(&body, len_at, expected);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    let (b, held, one) = (w.v(&body, "b"), w.v(&body, "held"), w.c.b.whole());
    let content = w.c.init_of(some, held);
    let none = w.c.taken(&[]);
    let expected = w.c.shell_of(some, b, content, one, none);
    let shell = w.field(&body, "pieces", 2);
    w.has_type(&body, shell, expected);
    let (b, held, one) = (w.v(&body, "b"), w.v(&body, "held"), w.c.b.whole());
    let len_at = w.c.b.field_ref(b, 0, "count");
    let value = w.c.b.proj(held, 1, "self");
    let len = w.c.b.proj(value, 0, "count");
    let expected = w.holds(u64_ty, len_at, len, one);
    let piece = w.field(&body, "pieces", 0);
    w.has_type(&body, piece, expected);
    // The cell of `base` is at the `n` the access states, and no some-type
    // (`lang.md` 2.10): it holds the block the content has.
    let old = |w: &mut World, body: &Body| {
        let held = w.v(body, "held");
        let value = w.c.b.proj(held, 1, "self");
        w.c.b.proj(value, 1, "base")
    };
    let cell = block_at_n(&mut w, &body);
    let (b, base, one) = (w.v(&body, "b"), old(&mut w, &body), w.c.b.whole());
    let base_at = w.c.b.field_ref(b, 1, "base");
    let expected = w.holds(cell, base_at, base, one);
    let piece = w.field(&body, "pieces", 1);
    w.has_type(&body, piece, expected);
    // mut b.base = fresh: a block of that length.
    let (base, piece) = (old(&mut w, &body), w.field(&body, "pieces", 1));
    let held = w.c.init_of(cell, base);
    // Over a content of class `free` a write is `forget` then `write`
    // (`lang.md` 2.10).
    let forgot = w.c.call(w.c.forget, &[cell, base_at, held, piece]);
    w.bind(&mut body, "forgot", forgot);
    let (b, access) = (w.v(&body, "b"), w.field(&body, "forgot", 0));
    let base_at = w.c.b.field_ref(b, 1, "base");
    let cell = block_at_n(&mut w, &body);
    let fresh = w.v(&body, "fresh");
    let wrote = w.c.call(w.c.write, &[cell, base_at, access, fresh]);
    w.bind(&mut body, "wrote", wrote);
    // The whole is the buffer with the new block, at the same `n`.
    let changed = after(&mut w, &body);
    let (content, shell, len, base) = (
        w.c.init_of(some, changed),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.field(&body, "wrote", 0),
    );
    let mend = w.c.b.mend(content, shell, &[len, base]);
    let (b, changed, one) = (w.v(&body, "b"), after(&mut w, &body), w.c.b.whole());
    let expected = w.holds(some, b, changed, one);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let (b, changed, one, whole) = (
        w.v(&body, "b"),
        after(&mut w, &body),
        w.c.b.whole(),
        w.v(&body, "whole"),
    );
    let given = w.holds(some, b, changed, one);
    let value = w.gives("access", given, whole);
    let rebase = w.define("rebase", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(rebase);
}

#[test]
fn the_cell_of_a_field_that_is_a_record_is_cut_again() {
    let mut w = World::new();
    let (u64_ty, point, line) = (w.c.u64_ty, w.ty(w.point), w.ty(w.line));
    let mut body = Body::default();
    let one = w.c.b.whole();
    let record = w.line;
    a_record(&mut w, &mut body, record, one);
    let o = w.v(&body, "o");
    let to = w.c.b.field_ref(o, 1, "to");
    let y = w.c.b.field_ref(to, 1, "y");
    let expected = w.c.ref_of(u64_ty);
    w.has_type(&body, y, expected);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "ends", cut);
    let (o, old, one) = (w.v(&body, "o"), w.v(&body, "old"), w.c.b.whole());
    let (to, end) = (w.c.b.field_ref(o, 1, "to"), w.c.b.proj(old, 1, "to"));
    let expected = w.holds(point, to, end, one);
    let piece = w.field(&body, "ends", 1);
    w.has_type(&body, piece, expected);
    let cut = w.c.b.cut(piece);
    w.bind(&mut body, "pieces", cut);
    let (o, old, one) = (w.v(&body, "o"), w.v(&body, "old"), w.c.b.whole());
    let (to, end) = (w.c.b.field_ref(o, 1, "to"), w.c.b.proj(old, 1, "to"));
    let (y, height) = (w.c.b.field_ref(to, 1, "y"), w.c.b.proj(end, 1, "y"));
    let expected = w.holds(u64_ty, y, height, one);
    let piece = w.field(&body, "pieces", 1);
    w.has_type(&body, piece, expected);
    let _ = line;
}

#[test]
fn an_uninit_record_is_filled_field_by_field() {
    let mut w = World::new();
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let mut body = Body::default();
    let at = w.c.ref_of(point);
    w.param(&mut body, Written::None, "p", at);
    let (p, empty, one) = (w.v(&body, "p"), w.c.uninit_of(point), w.c.b.whole());
    let access = w.c.access_of(point, p, empty, one);
    w.param(&mut body, Written::None, "access", access);
    let made = |w: &mut World, body: &Body| {
        let point = w.ty(w.point);
        let (three, four) = (w.c.b.u64_lit(3), w.c.b.u64_lit(4));
        let (p, value, one) = (w.v(body, "p"), w.point_at(three, four), w.c.b.whole());
        w.holds(point, p, value, one)
    };
    let given = made(&mut w, &body);
    let result = w.giving("access", given);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    // An empty record is cut into empty fields, and its shell says so.
    let (p, empty, one) = (w.v(&body, "p"), w.c.uninit_of(point), w.c.b.whole());
    let none = w.c.taken(&[]);
    let expected = w.c.shell_of(point, p, empty, one, none);
    let shell = w.field(&body, "pieces", 2);
    w.has_type(&body, shell, expected);
    for (field, name, value) in [(0, "x", 3), (1, "y", 4)] {
        let (p, empty, one) = (w.v(&body, "p"), w.c.uninit_of(u64_ty), w.c.b.whole());
        let at = w.c.b.field_ref(p, field, name);
        let expected = w.c.access_of(u64_ty, at, empty, one);
        let piece = w.field(&body, "pieces", field);
        w.has_type(&body, piece, expected);
        // mut p.x = 3;
        let (p, piece, value) = (
            w.v(&body, "p"),
            w.field(&body, "pieces", field),
            w.c.b.u64_lit(value),
        );
        let at = w.c.b.field_ref(p, field, name);
        let wrote = w.c.call(w.c.write, &[u64_ty, at, piece, value]);
        w.bind(&mut body, name, wrote);
    }
    // Empty fields mend to the empty record they were cut from.
    let (content, shell, x, y) = (
        w.c.uninit_of(point),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.field(&body, "pieces", 1),
    );
    let empty_again = w.c.b.mend(content, shell, &[x, y]);
    let access = w.v(&body, "access");
    let found = ok(w.type_in(&body, access));
    w.has_type(&body, empty_again, found);
    // Full ones mend to the constructor applied to them.
    let (three, four) = (w.c.b.u64_lit(3), w.c.b.u64_lit(4));
    let value = w.point_at(three, four);
    let (content, shell, x, y) = (
        w.c.init_of(point, value),
        w.field(&body, "pieces", 2),
        w.field(&body, "x", 0),
        w.field(&body, "y", 0),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    let expected = made(&mut w, &body);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let (given, whole) = (made(&mut w, &body), w.v(&body, "whole"));
    let value = w.gives("access", given, whole);
    let fill = w.define("fill", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(fill);
}

#[test]
fn a_record_whose_fields_are_forgotten_is_mended_empty() {
    let mut w = World::new();
    let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
    let mut body = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut body, one);
    let (p, empty, one) = (w.v(&body, "p"), w.c.uninit_of(point), w.c.b.whole());
    let given = w.c.access_of(point, p, empty, one);
    let result = w.giving("access", given);
    cut_point(&mut w, &mut body, |w| w.c.b.whole());
    // A `u64` needs nothing to end: each field is forgotten.
    for (field, name) in [(0, "x"), (1, "y")] {
        let (p, old) = (w.v(&body, "p"), w.v(&body, "old"));
        let (at, value) = (
            w.c.b.field_ref(p, field, name),
            w.c.b.proj(old, field, name),
        );
        let (held, piece) = (w.c.init_of(u64_ty, value), w.field(&body, "pieces", field));
        let forgot = w.c.call(w.c.forget, &[u64_ty, at, held, piece]);
        w.bind(&mut body, name, forgot);
    }
    // The shell still names the content of the cut, and the whole access
    // gives the record the content its fields have now.
    let (content, shell, x, y) = (
        w.c.uninit_of(point),
        w.field(&body, "pieces", 2),
        w.field(&body, "x", 0),
        w.field(&body, "y", 0),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    let (p, empty, one) = (w.v(&body, "p"), w.c.uninit_of(point), w.c.b.whole());
    let expected = w.c.access_of(point, p, empty, one);
    w.has_type(&body, mend, expected);
    w.bind(&mut body, "whole", mend);
    let (p, empty, one, whole) = (
        w.v(&body, "p"),
        w.c.uninit_of(point),
        w.c.b.whole(),
        w.v(&body, "whole"),
    );
    let given = w.c.access_of(point, p, empty, one);
    let value = w.gives("access", given, whole);
    let empty = w.define("empty", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(empty);
}

#[test]
fn a_cut_of_a_content_that_is_not_known_is_refused() {
    let mut w = World::new();
    let point = w.ty(w.point);
    let mut body = Body::default();
    let at = w.c.ref_of(point);
    w.param(&mut body, Written::None, "p", at);
    // `held: ghost Content(Point)` is neither `.Uninitialized` nor a value.
    let held = w.c.content_of(point);
    w.param(&mut body, Written::Ghost, "held", held);
    let (p, held, one) = (w.v(&body, "p"), w.v(&body, "held"), w.c.b.whole());
    let access = w.c.access_of(point, p, held, one);
    w.param(&mut body, Written::None, "access", access);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    assert_eq!(w.refused(&body, cut), Refused::ContentNotKnown);
    w.bind_as(&mut body, "pieces", w.c.unit_ty, cut);
    let seven = w.c.b.u64_lit(7);
    let blind = w.define("blind", body, w.c.u64_ty, seven);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(blind, Refused::ContentNotKnown);
}

// ---- the token a shell names ---------------------------------------------------------

/// `h: Pointer(Holder)`, `old: ghost Holder`, `access: Access(Holder, h, .Initialized(old),
/// 1)`, `other: Swap`, a token the cut did not give, and the cut, whose
/// pieces are the access to `n`, the token of `t` and the shell.
fn cut_holder(w: &mut World, body: &mut Body) {
    let holder = w.ty(w.holder);
    let at = w.c.ref_of(holder);
    w.param(body, Written::None, "h", at);
    w.param(body, Written::Ghost, "old", holder);
    let (h, old, one) = (w.v(body, "h"), w.v(body, "old"), w.c.b.whole());
    let access = w.holds(holder, h, old, one);
    w.param(body, Written::None, "access", access);
    let swap = w.ty(w.swap);
    w.param(body, Written::None, "other", swap);
    let access = w.v(body, "access");
    let cut = w.c.b.cut(access);
    w.bind(body, "pieces", cut);
}

/// `.Holder(old.n, t)`.
fn holder_with(w: &mut World, body: &Body, t: TermId) -> TermId {
    let old = w.v(body, "old");
    let n = w.c.b.proj(old, 0, "n");
    let head = w.c.b.ctor(w.holder_of);
    w.c.b.app(head, &[n, t])
}

#[test]
fn a_token_the_cut_did_not_give_does_not_hold_what_the_shell_names() {
    let mut w = World::new();
    let holder = w.ty(w.holder);
    let mut body = Body::default();
    cut_holder(&mut w, &mut body);
    // The content of the shell, with another token of the type of `t`: the
    // swap of `lang.md` 2.10, which gave two of one token.
    let old = w.v(&body, "old");
    let (content, shell, n, other) = (
        w.c.init_of(holder, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.v(&body, "other"),
    );
    let swapped = w.c.b.mend(content, shell, &[n, other]);
    assert_eq!(w.refused(&body, swapped), Refused::AnotherToken(1));
    // At part 1 the mend gives the content that names that token.
    let other = w.v(&body, "other");
    let moved = holder_with(&mut w, &body, other);
    let (content, shell, n, other) = (
        w.c.init_of(holder, moved),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.v(&body, "other"),
    );
    let renamed = w.c.b.mend(content, shell, &[n, other]);
    let (h, other, one) = (w.v(&body, "h"), w.v(&body, "other"), w.c.b.whole());
    let moved = holder_with(&mut w, &body, other);
    let expected = w.holds(holder, h, moved, one);
    w.has_type(&body, renamed, expected);
    // The token the cut gave gives the content of the shell back.
    let old = w.v(&body, "old");
    let (content, shell, n, t) = (
        w.c.init_of(holder, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[n, t]);
    let (h, old, one) = (w.v(&body, "h"), w.v(&body, "old"), w.c.b.whole());
    let expected = w.holds(holder, h, old, one);
    w.has_type(&body, mend, expected);
}

#[test]
fn a_token_of_an_earlier_cut_of_the_cell_is_not_the_one_a_later_shell_names() {
    let mut w = World::new();
    let holder = w.ty(w.holder);
    let mut body = Body::default();
    cut_holder(&mut w, &mut body);
    // The cell is mended at part 1 to hold `other` in `t`, and cut again.
    let other = w.v(&body, "other");
    let moved = holder_with(&mut w, &body, other);
    let (content, shell, n, other) = (
        w.c.init_of(holder, moved),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.v(&body, "other"),
    );
    let mend = w.c.b.mend(content, shell, &[n, other]);
    w.bind(&mut body, "whole", mend);
    let whole = w.v(&body, "whole");
    let cut = w.c.b.cut(whole);
    w.bind(&mut body, "again", cut);
    // The token of the first cut stands where the second gave `other`.
    let other = w.v(&body, "other");
    let moved = holder_with(&mut w, &body, other);
    let (content, shell, n, stale) = (
        w.c.init_of(holder, moved),
        w.field(&body, "again", 2),
        w.field(&body, "again", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[n, stale]);
    assert_eq!(w.refused(&body, mend), Refused::AnotherToken(1));
}

#[test]
fn a_token_of_a_type_a_parameter_fills_in_is_known_by_the_shell_alone() {
    let mut w = World::new();
    let mut body = Body::default();
    let tracked = w.c.b.sort_of(SortClass::Tracked);
    w.param(&mut body, Written::Ghost, "T", tracked);
    let boxed_of = |w: &mut World, body: &Body| {
        let head = w.ty(w.boxed);
        let t = w.v(body, "T");
        w.c.b.app(head, &[t])
    };
    let boxed = boxed_of(&mut w, &body);
    let at = w.c.ref_of(boxed);
    w.param(&mut body, Written::None, "b", at);
    let boxed = boxed_of(&mut w, &body);
    w.param(&mut body, Written::Ghost, "old", boxed);
    let (b, old, one, boxed) = (
        w.v(&body, "b"),
        w.v(&body, "old"),
        w.c.b.whole(),
        boxed_of(&mut w, &body),
    );
    let access = w.holds(boxed, b, old, one);
    w.param(&mut body, Written::None, "access", access);
    let t = w.v(&body, "T");
    w.param(&mut body, Written::None, "other", t);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    // Any `T` a later instance fills in may have two values: a token of it
    // the cut did not give holds what it is.
    let (old, boxed) = (w.v(&body, "old"), boxed_of(&mut w, &body));
    let (content, shell, n, other) = (
        w.c.init_of(boxed, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.v(&body, "other"),
    );
    let mend = w.c.b.mend(content, shell, &[n, other]);
    assert_eq!(w.refused(&body, mend), Refused::AnotherToken(1));
}

/// `o: Pointer(R)`, `old: ghost R` and `access: Access(R, o, .Initialized(old), part)`.
fn a_record(w: &mut World, body: &mut Body, record: TypeConId, part: TermId) {
    let record = w.ty(record);
    let at = w.c.ref_of(record);
    w.param(body, Written::None, "o", at);
    w.param(body, Written::Ghost, "old", record);
    let (o, old) = (w.v(body, "o"), w.v(body, "old"));
    let access = w.holds(record, o, old, part);
    w.param(body, Written::None, "access", access);
}

/// The access to the cell an owner points to, as its content holds it:
/// `Access(u64, old.at, .Uninitialized, part)`.
fn owned(w: &mut World, body: &Body, part: TermId) -> TermId {
    let u64_ty = w.c.u64_ty;
    let old = w.v(body, "old");
    let (at, empty) = (w.c.b.proj(old, 0, "at"), w.c.uninit_of(u64_ty));
    w.c.access_of(u64_ty, at, empty, part)
}

#[test]
fn a_token_the_content_holds_comes_out_at_the_cut_and_goes_back_at_the_mend() {
    let mut w = World::new();
    let owner = w.ty(w.owner);
    let mut body = Body::default();
    let one = w.c.b.whole();
    let record = w.owner;
    a_record(&mut w, &mut body, record, one);
    let (o, old, one) = (w.v(&body, "o"), w.v(&body, "old"), w.c.b.whole());
    let given = w.holds(owner, o, old, one);
    let result = w.giving("access", given);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    // At part 1 the token comes out as itself.
    let one = w.c.b.whole();
    let expected = owned(&mut w, &body, one);
    let token = w.field(&body, "pieces", 1);
    w.has_type(&body, token, expected);
    let old = w.v(&body, "old");
    let (content, shell, at, held) = (
        w.c.init_of(owner, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[at, held]);
    w.bind(&mut body, "whole", mend);
    let (o, old, one, whole) = (
        w.v(&body, "o"),
        w.v(&body, "old"),
        w.c.b.whole(),
        w.v(&body, "whole"),
    );
    let given = w.holds(owner, o, old, one);
    let value = w.gives("access", given, whole);
    let open = w.define("open", body, result, value);
    let region = Region::new();
    w.check(&region).accepts(open);
}

#[test]
fn below_part_one_a_token_comes_out_at_its_part_scaled() {
    let mut w = World::new();
    let mut body = Body::default();
    let third = w.c.b.part(1, 3);
    let record = w.owner;
    a_record(&mut w, &mut body, record, third);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    // part_product(1/3, 1): the part of the token inside the part of its cell.
    let (third, one) = (w.c.b.part(1, 3), w.c.b.whole());
    let scaled = w.c.call(w.c.part_of, &[third, one]);
    let expected = owned(&mut w, &body, scaled);
    let token = w.field(&body, "pieces", 1);
    w.has_type(&body, token, expected);
    // The fixture declares `part_product` with no body, so the product stands as
    // it is written; the definition of `memory.lus` computes it.
    let shown = w.shown_type(&body, token);
    assert!(shown.ends_with(", part_product(1/3, 1))"), "{shown}");
}

#[test]
fn below_a_part_that_is_no_literal_a_token_comes_out_at_the_product() {
    let mut w = World::new();
    let mut body = Body::default();
    w.param(&mut body, Written::Ghost, "q", w.c.part_ty);
    let record = w.ty(w.owner);
    let at = w.c.ref_of(record);
    w.param(&mut body, Written::None, "o", at);
    w.param(&mut body, Written::Ghost, "old", record);
    let (o, old, q) = (w.v(&body, "o"), w.v(&body, "old"), w.v(&body, "q"));
    let access = w.holds(record, o, old, q);
    w.param(&mut body, Written::None, "access", access);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    let token = w.field(&body, "pieces", 1);
    let shown = w.shown_type(&body, token);
    // `q` is the fifth name back from where the token stands.
    assert!(shown.ends_with(", part_product(#4, 1))"), "{shown}");
}

#[test]
fn a_cut_of_an_access_at_a_part_that_is_no_literal_is_refused() {
    // The access is at a part `q` nothing is known of. With `Equal(q, 1)` and
    // the access cast along it, the cut is that of a whole access.
    let mut w = World::new();
    let mut body = Body::default();
    w.param(&mut body, Written::Ghost, "q", w.c.part_ty);
    let record = w.ty(w.seer);
    let at = w.c.ref_of(record);
    w.param(&mut body, Written::None, "o", at);
    w.param(&mut body, Written::Ghost, "old", record);
    let (o, old, q) = (w.v(&body, "o"), w.v(&body, "old"), w.v(&body, "q"));
    let access = w.holds(record, o, old, q);
    w.param(&mut body, Written::None, "access", access);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    assert_eq!(w.refused(&body, cut), Refused::HoldsNoPart(1));
}

#[test]
fn a_cut_below_part_one_of_a_content_that_holds_a_token_with_no_part_is_refused() {
    let mut w = World::new();
    let mut body = Body::default();
    let half = w.c.b.part(1, 2);
    let record = w.seer;
    a_record(&mut w, &mut body, record, half);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    assert_eq!(w.refused(&body, cut), Refused::HoldsNoPart(1));
    w.bind_as(&mut body, "pieces", w.c.unit_ty, cut);
    let seven = w.c.b.u64_lit(7);
    let shared = w.define("shared", body, w.c.u64_ty, seven);
    let region = Region::new();
    let checked = w.check(&region);
    checked.refuses(shared, Refused::HoldsNoPart(1));
    assert_eq!(checked.only(shared).code.number(), 4019);

    // At part 1 the token comes out as itself.
    let mut w = World::new();
    let mut body = Body::default();
    let one = w.c.b.whole();
    let record = w.seer;
    a_record(&mut w, &mut body, record, one);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    w.bind(&mut body, "pieces", cut);
    let (token, expected) = (w.field(&body, "pieces", 1), w.c.b.global(w.prophecy));
    w.has_type(&body, token, expected);
}

#[test]
fn a_form_that_takes_a_token_stands_in_code_only() {
    let mut w = World::new();
    let mut body = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut body, one);
    // pieces: 0 _ = cut(access): nothing is counted in a binding written
    // `ghost`, and the access would be cut for nobody.
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    let ty = ok(w.type_in(&body, cut));
    let seven = w.c.b.u64_lit(7);
    let erased = w.c.b.let_written(Written::Ghost, "pieces", ty, cut, seven);
    let ty = w.c.b.pi(&body.params, w.c.u64_ty);
    let lam = w.c.b.lam(&body.params, erased);
    let ghost = w.c.b.define("ghost", ty, lam);
    let region = Region::new();
    let checked = w.check(&region);
    let errors = checked.errors_of(ghost);
    assert!(
        errors
            .iter()
            .any(|error| error.code == CheckCode::ActionNotInCode),
        "{errors:#?}"
    );
}

#[test]
fn a_tracked_function_makes_no_cell_and_cuts_and_mends() {
    // A tracked function emits no code: the cell of a local has no frame
    // there.
    let mut w = World::new();
    let mut body = Body::default();
    a_local(&mut w, &mut body);
    let (frame, access) = (
        w.field(&body, "cell", CELL_FRAME),
        w.field(&body, "cell", CELL_ACCESS),
    );
    let end = w.c.b.end(frame, access);
    w.bind(&mut body, "done", end);
    let unit = w.c.b.ctor(w.c.unit_of);
    let framed = w.define_of("framed", body, w.c.unit_ty, unit, PiClass::Tracked);
    // A cut and a mend are moves of the checker, and stand in one.
    let point = w.ty(w.point);
    let mut body = Body::default();
    let half = w.c.b.part(1, 2);
    a_point(&mut w, &mut body, half);
    let (p, old, half) = (w.v(&body, "p"), w.v(&body, "old"), w.c.b.part(1, 2));
    let given = w.holds(point, p, old, half);
    let result = w.giving("access", given);
    cut_point(&mut w, &mut body, |w| w.c.b.part(1, 2));
    let old = w.v(&body, "old");
    let (content, shell, x, y) = (
        w.c.init_of(point, old),
        w.field(&body, "pieces", 2),
        w.field(&body, "pieces", 0),
        w.field(&body, "pieces", 1),
    );
    let mend = w.c.b.mend(content, shell, &[x, y]);
    w.bind(&mut body, "whole", mend);
    let (p, old, half, whole) = (
        w.v(&body, "p"),
        w.v(&body, "old"),
        w.c.b.part(1, 2),
        w.v(&body, "whole"),
    );
    let given = w.holds(point, p, old, half);
    let value = w.gives("access", given, whole);
    let moved = w.define_of("moved", body, result, value, PiClass::Tracked);
    let region = Region::new();
    let checked = w.check(&region);
    let errors = checked.errors_of(framed);
    assert!(!errors.is_empty());
    assert!(
        errors
            .iter()
            .all(|error| error.code == CheckCode::ActionNotInCode),
        "{errors:#?}"
    );
    checked.accepts(moved);
}

// ---- a string literal -----------------------------------------------------------------

#[test]
fn a_string_literal_is_read_through_its_frozen() {
    let mut w = World::new();
    let str_ty = w.c.str_ty;
    let mut body = Body::default();
    // The three readings: the address of the bytes, the bytes, and the
    // fact that holds of them.
    let text = w.c.b.str_lit("hello");
    let expected = w.c.ref_of(str_ty);
    w.has_type(&body, text, expected);
    let bytes = w.c.b.str_bytes("hello");
    w.has_type(&body, bytes, str_ty);
    let fact = w.c.b.str_frozen("hello");
    let held = w.c.init_of(str_ty, bytes);
    let expected = w.c.call(w.c.frozen, &[str_ty, text, held]);
    w.has_type(&body, fact, expected);
    assert_eq!(w.c.b.print(bytes), "\"hello\"");
    assert_eq!(w.c.b.print(fact), "Frozen(\"hello\")");
    // thaw gives an access of some part, which `peek` reads through and
    // gives back.
    let goal = w.c.call(w.c.splits, &[str_ty]);
    let splits = w.c.b.decided(goal);
    let thawed = w.c.call(w.c.thaw, &[str_ty, text, held, splits, fact]);
    w.bind(&mut body, "thawed", thawed);
    let (part, access) = (w.field(&body, "thawed", 0), w.field(&body, "thawed", 1));
    let read = w.c.call(w.peek, &[text, bytes, part, access]);
    w.bind(&mut body, "read", read);
    let (part, access) = (w.field(&body, "thawed", 0), w.field(&body, "read", 0));
    let spare = w.c.call(w.discard, &[str_ty, text, held, part, access]);
    w.bind(&mut body, "spare", spare);
    let unit = w.c.b.ctor(w.c.unit_of);
    let say = w.define("say", body, w.c.unit_ty, unit);
    let region = Region::new();
    w.check(&region).accepts(say);
}

#[test]
fn two_literals_of_the_same_bytes_are_one_and_others_are_not() {
    let mut w = World::new();
    let (hello, again, other) = (
        w.c.b.str_bytes("hello"),
        w.c.b.str_bytes("hello"),
        w.c.b.str_bytes("world"),
    );
    let (fact, text) = (w.c.b.str_frozen("hello"), w.c.b.str_lit("hello"));
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let mut same = |one: TermId, other: TermId| {
        let (one, other) = (
            ok(eval(&cx, &Env::empty(), one)),
            ok(eval(&cx, &Env::empty(), other)),
        );
        let at = ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(
            &mut cx,
            &mut levels,
            at,
            &one,
            &other,
            &mut NoSolving,
        ))
        .is_equal()
    };
    assert!(same(hello, again));
    assert!(!same(hello, other));
    // The bytes are no address, and the fact is neither.
    assert!(!same(hello, text));
    assert!(!same(hello, fact));
}

// ---- parts ------------------------------------------------------------------------------

#[test]
fn a_part_is_its_one_spelling() {
    // A part is data, its continued fraction (`lang.md` 2.10): `2/4` and
    // `1/2` are written alike, so they are one value.
    let mut w = World::new();
    let (half, two_quarters, one, whole) = (
        w.c.b.part(1, 2),
        w.c.b.part(2, 4),
        w.c.b.part(3, 3),
        w.c.b.whole(),
    );
    let body = Body::default();
    w.has_type(&body, half, w.c.part_ty);
    w.has_type(&body, two_quarters, w.c.part_ty);
    assert_eq!(w.c.b.print(half), "1/2");
    assert_eq!(w.c.b.print(two_quarters), "1/2");
    assert_eq!(w.c.b.print(whole), "1");
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    fn value<'r>(cx: &Cx<'r>, term: TermId) -> Value<'r> {
        ok(eval(cx, &Env::empty(), term))
    }
    let mut same = |cx: &mut Cx, one: TermId, other: TermId| {
        let (one, other) = (value(cx, one), value(cx, other));
        let at = ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(cx, &mut levels, at, &one, &other, &mut NoSolving)).is_equal()
    };
    assert!(same(&mut cx, half, two_quarters));
    assert!(same(&mut cx, one, whole));
    assert!(!same(&mut cx, half, whole));
    // The spelling of each fraction, read back.
    let read = |cx: &Cx, term: TermId| ok(lus_core::part::value(cx, &value(cx, term), 0));
    assert_eq!(
        read(&cx, two_quarters).map(|part| part.to_string()),
        Some("1/2".to_string())
    );
    assert_eq!(
        read(&cx, whole).map(|part| part.to_string()),
        Some("1".to_string())
    );
    // A part is above zero (`lang.md` 2.11): no zero has a spelling.
    let number = |n: u32| lus_core::nat::BigUint::from(n);
    assert_eq!(lus_core::part::spelling(&number(0), &number(2)), None);
    assert_eq!(lus_core::part::spelling(&number(1), &number(0)), None);
    // `7/3` is `2 + 1/3`, and `3` is the last term.
    let terms = lus_core::part::spelling(&number(7), &number(3));
    assert_eq!(terms, Some(vec![number(2), number(3)]));
}

// ---- what a cut gives is a new value ---------------------------------------------------

#[test]
fn two_cuts_of_one_access_are_two_values() {
    let mut w = World::new();
    let mut body = Body::default();
    let one = w.c.b.whole();
    a_point(&mut w, &mut body, one);
    let access = w.v(&body, "access");
    let cut = w.c.b.cut(access);
    let ty = ok(w.type_in(&body, cut));
    // { pieces = cut(access); pieces }, twice.
    let bound = w.c.b.var(0);
    let first = w.c.b.let_in("pieces", ty, cut, bound);
    let bound = w.c.b.var(0);
    let second = w.c.b.let_in("pieces", ty, cut, bound);
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let env = Env::empty()
        .push(&region, Value::var(Lvl(0)))
        .push(&region, Value::var(Lvl(1)))
        .push(&region, Value::var(Lvl(2)));
    let (one, other) = (ok(eval(&cx, &env, first)), ok(eval(&cx, &env, second)));
    assert!(matches!(&one, Value::Rigid(Head::Bound(..), _)));
    let at = ConvAt {
        depth: Lvl(3),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let same = ok(convert(
        &mut cx,
        &mut levels,
        at,
        &one,
        &other,
        &mut NoSolving,
    ));
    assert!(!same.is_equal());
    let itself = ok(convert(
        &mut cx,
        &mut levels,
        at,
        &one,
        &one,
        &mut NoSolving,
    ));
    assert!(itself.is_equal());
}

// ---- the class and the size of the types of memory -------------------------------------

#[test]
fn a_frame_mark_is_a_token_and_an_address_is_one_word() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let address = w.c.ref_of(u64_ty);
    let at = w.c.b.var(0);
    let mark = w.c.b.frame_ty(at);
    let mut levels = w.c.b.level_graph();
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let env = Env::empty().push(&region, Value::var(Lvl(0)));
    let address = ok(eval(&cx, &env, address));
    let types = [address];
    let mark = ok(eval(&cx, &env, mark));
    assert_eq!(
        ok(class_of(&cx, class::Locals::Types(&types), &mark)),
        Class4::Tracked
    );
    assert_eq!(
        ok(class_of(&cx, class::Locals::Types(&types), &address)),
        Class4::Many
    );
    // A token has no size, and a `Pointer(T)` has one whatever it points to.
    let sized = ok(no_size(&mut cx, &mut levels, Lvl(1), &address, &[], &[]));
    assert!(matches!(sized, NoSize::No(SizeReason::Extern(id)) if id == w.c.ref_type));
    assert!(ok(no_size(&mut cx, &mut levels, Lvl(1), &mark, &[], &[])).is_yes());
}

// ---- splits -----------------------------------------------------------------------------

#[test]
fn a_type_splits_when_every_token_it_holds_has_a_part() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    let token = w.c.b.global(w.prophecy);
    let (point, owner, seer) = (w.ty(w.point), w.ty(w.owner), w.ty(w.seer));
    // Under `at: Pointer(u64)`, an access and an `Allocation` at that address.
    let (at, empty, one) = (w.c.b.var(0), w.c.uninit_of(u64_ty), w.c.b.whole());
    let access = w.c.access_of(u64_ty, at, empty, one);
    let (at, heap, one) = (w.c.b.var(0), w.c.b.global(w.c.heap), w.c.b.whole());
    let alloc = w.c.call(w.c.alloc, &[u64_ty, at, heap, one]);
    // A shell has a part and holds no token (`lang.md` 3.7).
    let (at, empty, half) = (w.c.b.var(0), w.c.uninit_of(u64_ty), w.c.b.part(1, 2));
    let none = w.c.taken(&[]);
    let shell = w.c.shell_of(u64_ty, at, empty, half, none);
    let address = w.c.ref_of(u64_ty);
    let x = w.c.b.written(Written::None, "x", u64_ty);
    let function = w.c.b.pi(&[x], token);
    let field = w.c.b.written(Written::None, "sight", token);
    let pair = w.c.b.tuple_ty(&[field]);
    // An access to a cell holds what the content of the cell holds.
    let seer_at = w.c.ref_of(seer);
    let (at, empty, one) = (w.c.b.var(0), w.c.uninit_of(seer), w.c.b.whole());
    let to_a_seer = w.c.access_of(seer, at, empty, one);
    let mut levels = w.c.b.level_graph();
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let no_part = Splits::No(NoPart::Holds(w.prophecy));
    let cases = [
        (u64_ty, address, Splits::Yes),
        (point, address, Splits::Yes),
        (address, address, Splits::Yes),
        (access, address, Splits::Yes),
        (alloc, address, Splits::Yes),
        (shell, address, Splits::Yes),
        (owner, address, Splits::Yes),
        (function, address, Splits::Yes),
        (token, address, no_part.clone()),
        (seer, address, no_part.clone()),
        (pair, address, no_part.clone()),
        (to_a_seer, seer_at, no_part),
    ];
    for (ty, under, expected) in cases {
        let under = ok(eval(&cx, &Env::empty(), under));
        let env = Env::empty().push(&region, Value::var(Lvl(0)));
        let value = ok(eval(&cx, &env, ty));
        let types = [under];
        let found = ok(splits(
            &mut cx,
            &mut levels,
            class::Locals::Types(&types),
            &value,
            &[],
        ));
        let shown = w.c.b.print_in(&cx, ty);
        assert_eq!(found, expected, "{shown}");
    }
}

#[test]
fn a_type_variable_splits_by_its_sort_or_by_a_hypothesis() {
    let mut w = World::new();
    let sorts = [
        (SortClass::Many, Splits::Yes),
        (SortClass::Zero, Splits::Yes),
        (SortClass::One, Splits::No(NoPart::Unknown)),
        (SortClass::Tracked, Splits::No(NoPart::Unknown)),
        (SortClass::Any, Splits::No(NoPart::Unknown)),
    ];
    let var = w.c.b.var(0);
    let hypothesis = w.c.call(w.c.splits, &[var]);
    for (sort, expected) in sorts {
        let sort = w.c.b.sort_of(sort);
        let mut levels = w.c.b.level_graph();
        let region = Region::new();
        let mut cx = w.c.b.take_cx(&region);
        let env = Env::empty().push(&region, Value::var(Lvl(0)));
        let types = [ok(eval(&cx, &Env::empty(), sort))];
        let ty = Value::var(Lvl(0));
        let locals = class::Locals::Types(&types);
        let found = ok(splits(&mut cx, &mut levels, locals, &ty, &[]));
        assert_eq!(found, expected);
        // `splits: Splits(T)` in scope says it of any `T`.
        let known = [ok(eval(&cx, &env, hypothesis))];
        let found = ok(splits(&mut cx, &mut levels, locals, &ty, &known));
        assert_eq!(found, Splits::Yes);
        let (store, signature, _) = cx.into_parts();
        w.c.b.store = store;
        w.c.b.signature = signature;
    }
}

/// A family of facts is a fact of the form of the judgment (`lang.md`
/// section 3): `each: function (n: u64) -> Splits(F(n))` says it of `F(x)`
/// for any `x`, read at the instance matching finds. It says nothing of a
/// type that is no instance of `F`.
#[test]
fn a_family_of_facts_splits_each_instance_it_names() {
    let mut w = World::new();
    let u64_ty = w.c.u64_ty;
    // Under [F: function (n: u64) -> tracked Type, x: u64].
    let n = w.c.b.written(Written::None, "n", u64_ty);
    let tracked = w.c.b.sort_of(SortClass::Tracked);
    let family = w.c.b.pi(&[n], tracked);
    // `function (n: u64) -> Splits(F(n))` under [F, x]: `F` is index 2 under
    // `n`.
    let n = w.c.b.written(Written::None, "n", u64_ty);
    let (f, bound) = (w.c.b.var(2), w.c.b.var(0));
    let at_n = w.c.b.app(f, &[bound]);
    let says = w.c.call(w.c.splits, &[at_n]);
    let each = w.c.b.pi(&[n], says);
    // `F(x)`, and `(first: F(x))`, under [F, x].
    let (f, x) = (w.c.b.var(1), w.c.b.var(0));
    let at_x = w.c.b.app(f, &[x]);
    let first = w.c.b.written(Written::None, "first", at_x);
    let pair = w.c.b.tuple_ty(&[first]);
    let mut levels = w.c.b.level_graph();
    let region = Region::new();
    let mut cx = w.c.b.take_cx(&region);
    let env = Env::empty()
        .push(&region, Value::var(Lvl(0)))
        .push(&region, Value::var(Lvl(1)));
    let types = [
        ok(eval(&cx, &Env::empty(), family)),
        ok(eval(&cx, &Env::empty(), u64_ty)),
    ];
    let locals = class::Locals::Types(&types);
    let known = [ok(eval(&cx, &env, each))];
    for ty in [at_x, pair] {
        let value = ok(eval(&cx, &env, ty));
        let found = ok(splits(&mut cx, &mut levels, locals, &value, &[]));
        assert_eq!(found, Splits::No(NoPart::Unknown));
        let found = ok(splits(&mut cx, &mut levels, locals, &value, &known));
        assert_eq!(found, Splits::Yes);
    }
}
