//! The lowering of memory where an address is a value and the right to use
//! it a token (`lang.md` 2.10 and 5), on core terms made by hand with
//! `lus_core::testing`: the cell of a local is a slot, the address of a
//! field an offset, a read one load and a write one store, and a token, a
//! cut and a mend nothing.
//!
//! The fixture is `lus_core::testing::Cells`, which stands for `memory.lus`,
//! with the declarations of the library a test needs beside it. A
//! declaration that runs has the binders `std/memory.lus` gives it, in
//! order, since the table of instructions reads an argument by its place;
//! the type of an erased binder is the simplest that checks. Each definition
//! is counted by the checker, which has to accept it, then lowered and run
//! by the interpreter of the runtime IR.
//!
//! The last sections lower a whole program from its `main`, which takes the
//! `Host` and gives it back (`lang.md` 4.2), and put constants in read-only
//! static data (`lang.md` 2.15). One program of each kind is built by
//! `clang` and run at `-O0` and at `-O2`. The `pub` definitions of the root
//! module are C symbols, which a C caller compiled by `clang` calls
//! (`lang.md` 5).

use lus_kernel::Checked;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, Link, OptLevel, run as run_built};
use lus_backend::layout::{Layouts, Target};
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::lower::{Entries, Exported, LowerError, lower_entries};
use lus_backend::rir::interp::{Steps, Strict, Value as RunValue, run_function, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{DataId, Datum, End, FuncId, Function, Lay, Op, Program, Ty};
use lus_core::check::CheckError;
use lus_core::check::action::fill_actions;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::SizeReason;
use lus_core::check::typing::{Locals, type_of};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Arm, Cells};
use lus_core::value::Value;
use lus_term::check::{CheckInfo, Kind};
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Name, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::Written;
use lus_term::term::{
    Binder, CELL_ACCESS, CELL_AT, CELL_FRAME, FixKind, PiClass, SortClass, Unfold,
};
use lus_testkit::with_big_stack;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- names in scope ---------------------------------------------------------------

/// The names in scope, the last one innermost.
#[derive(Clone, Default)]
struct Names(Vec<String>);

impl Names {
    fn push(&mut self, name: &str) {
        self.0.push(name.to_string());
    }

    /// The variable of a name, the innermost of that name.
    fn var(&self, c: &mut Cells, name: &str) -> TermId {
        let Some(at) = self.0.iter().rposition(|found| found == name) else {
            panic!("no `{name}` in scope");
        };
        c.b.var((self.0.len() - 1 - at) as u32)
    }
}

/// A telescope written binder by binder, each type under the names of the
/// binders before it.
#[derive(Clone, Default)]
struct Sig {
    names: Names,
    binders: Vec<Binder>,
}

impl Sig {
    fn bind(&mut self, c: &mut Cells, written: Written, name: &str, ty: TermId) {
        self.binders.push(c.b.written(written, name, ty));
        self.names.push(name);
    }

    fn var(&self, c: &mut Cells, name: &str) -> TermId {
        self.names.var(c, name)
    }

    /// The function type of the binders up to `params`, to the tuple of the
    /// ones after them.
    fn function(&self, c: &mut Cells, params: usize, class: PiClass) -> TermId {
        let (taken, given) = self.binders.split_at(params);
        let result = c.b.tuple_ty(given);
        c.b.pi_of(taken, result, class)
    }
}

// ---- the fixture ------------------------------------------------------------------

/// The library with the records and the declarations of the tests.
struct World {
    c: Cells,
    /// `Point = type { Point(x: u64, y: u64) }`.
    point: TypeConId,
    point_of: CtorId,
    /// `Option = type (T: Type) { None, Some(value: T) }`.
    option: TypeConId,
    none: CtorId,
    some: CtorId,
    /// `extern Heap: tracked Type`.
    heap_ty: TermId,
    /// `Host(.Nil)`, the `Host` `main` takes.
    host_ty: TermId,
    /// `extern Host: function (done: List(Event)) -> tracked Type`.
    host_former: GlobalId,
    /// `List(Event)`.
    events_ty: TermId,
    /// `.Nil` of it.
    nil_events: TermId,
    /// `allocate` of `memory.lus`.
    alloc: GlobalId,
    /// `deallocate` of `memory.lus`.
    free: GlobalId,
    /// `read_at` of `memory.lus`.
    read_at: GlobalId,
    /// `index` of `memory.lus`.
    index: GlobalId,
    /// `Result = type (T: Type, E: Type) { Ok(value: T), Error(error: E) }`.
    result: TypeConId,
    ok: CtorId,
    error: CtorId,
    /// `nat` of `fixed_integers.lus`, which reads a `u64` as a `Natural`.
    nat: GlobalId,
    /// `allocate_array` of `memory.lus`.
    alloc_array: GlobalId,
    /// `resize_array` of `memory.lus`.
    resize_array: GlobalId,
    /// `deallocate_array` of `memory.lus`.
    free_array: GlobalId,
    /// `deallocate_libc` of `memory.lus`.
    free_libc: GlobalId,
    /// `move_array` of `memory.lus`.
    move_array: GlobalId,
    /// `alloca` of `memory.lus`.
    alloca: GlobalId,
    /// `write_at` of `memory.lus`.
    write_at: GlobalId,
    /// `move_out_at` of `memory.lus`.
    move_out_at: GlobalId,
    /// `slice` of `memory.lus`.
    slice: GlobalId,
    /// `exit` of `effects.lus`.
    exit: GlobalId,
    /// `extern recast: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), U: Type, to: Pointer(U), access: Access(at, content)) ->
    /// (access: Access(to, .Uninitialized))`. No library declares it: it stands for
    /// the moves of the checker on the access to an array, which cut it by
    /// range.
    recast: GlobalId,
    /// `puts` of `effects.lus`.
    puts: GlobalId,
    /// `extern discard: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), part: Part, access: Access(at, content, part)) -> Unit`.
    discard: GlobalId,
    /// `Decision = type { Yes, No }`, what a comparison gives. The proofs its
    /// constructors hold in `prelude.lus` are erased, and left out here.
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    /// `.Unsigned` of `Sign` and `.Bits64` of `Width`, the keys of `u64`.
    unsigned: CtorId,
    w64: CtorId,
    /// `lt` of `fixed_integers.lus`: `function (sign: const Sign, width: const
    /// Width, a: u64, b: u64) -> Dec`.
    lt: GlobalId,
    /// `fixed_integer_sum` of `fixed_integers.lus`: `function (sign: const Sign, width:
    /// const Width, a: u64, b: u64, fits) -> u64`.
    add: GlobalId,
    /// The qualified name of each definition a test writes.
    defined: BTreeMap<GlobalId, String>,
}

impl World {
    fn new() -> World {
        let mut c = Cells::new();
        // `Sign`, `Width` and `Integer` of them are the keys of an operation
        // on integers (`lang.md` 2.11), and `u64` is `FixedInteger(.Unsigned,
        // .Bits64)`, as `fixed_integers.lus` defines it.
        let (sign, width) = (c.sign, c.width);
        let (unsigned, w64) = (c.signs[0], c.widths[3]);
        let (u64_ty, str_ty, part_ty, unit_ty) = (c.u64_ty, c.str_ty, c.part_ty, c.unit_ty);

        let point = c.b.declare_type("Point", &[], &[]);
        let x = c.b.written(Written::None, "x", u64_ty);
        let y = c.b.written(Written::None, "y", u64_ty);
        let point_of = c.b.declare_ctor(point, "Point", &[x, y], &[]);

        // Natural = ghost type { Zero, Successor(pred: Natural) }, the type of a length.
        let nat = c.b.declare_type_of("Natural", &[], &[], Some(Class::Zero));
        let zero = c.b.declare_ctor(nat, "Zero", &[], &[]);
        let nat_ty = c.b.type_con(nat);
        let pred = c.b.written(Written::None, "pred", nat_ty);
        let succ = c.b.declare_ctor(nat, "Successor", &[pred], &[]);
        let builtins = c.b.signature.builtins_mut();
        builtins.set(Known::PreludeNatural, Found::Type(nat));
        builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
        builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));

        let sort = c.b.sort();
        let param = c.b.erased("T", sort);
        let option = c.b.declare_type("Option", &[param], &[]);
        let none = c.b.declare_ctor(option, "None", &[], &[]);
        let under_t = c.b.var(0);
        let value = c.b.written(Written::None, "value", under_t);
        let some = c.b.declare_ctor(option, "Some", &[value], &[]);

        let tracked = c.b.sort_of(SortClass::Tracked);
        let heap = c.b.declare("Heap", tracked);
        let heap_ty = c.b.global(heap);
        let (host, events_ty, nil_events, host_ty) = c.b.declare_host();

        // alloc: function (T: linear Type, state: Heap) -> (state, made:
        //     Option((at: Pointer(T), access: Access(at, .Uninitialized), alloc:
        //     Allocation(at))))
        let mut sig = Sig::default();
        let one = c.b.sort_of(SortClass::One);
        sig.bind(&mut c, Written::None, "T", one);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let mut inner = sig.clone();
        let cell = inner.var(&mut c, "T");
        let at = c.ref_of(cell);
        inner.bind(&mut c, Written::None, "at", at);
        let (cell, at, one) = (inner.var(&mut c, "T"), inner.var(&mut c, "at"), c.b.whole());
        let empty = c.uninit_of(cell);
        let access = c.access_of(cell, at, empty, one);
        inner.bind(&mut c, Written::None, "access", access);
        let (cell, at, by, one) = (
            inner.var(&mut c, "T"),
            inner.var(&mut c, "at"),
            c.b.global(c.heap),
            c.b.whole(),
        );
        let owned = c.call(c.alloc, &[cell, at, by, one]);
        inner.bind(&mut c, Written::None, "alloc", owned);
        let given = c.b.tuple_ty(&inner.binders[3..]);
        let head = c.b.type_con(option);
        let made = c.b.app(head, &[given]);
        sig.bind(&mut c, Written::None, "made", made);
        let ty = sig.function(&mut c, 2, PiClass::Computed);
        let alloc = c.b.declare("allocate", ty);

        // free: function (T: linear Type, state: Heap, at: Pointer(T), access:
        //     Access(at, .Uninitialized), alloc: Allocation(at)) -> (state)
        let mut sig = Sig::default();
        let one = c.b.sort_of(SortClass::One);
        sig.bind(&mut c, Written::None, "T", one);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let cell = sig.var(&mut c, "T");
        let at = c.ref_of(cell);
        sig.bind(&mut c, Written::None, "at", at);
        let (cell, at, one) = (sig.var(&mut c, "T"), sig.var(&mut c, "at"), c.b.whole());
        let empty = c.uninit_of(cell);
        let access = c.access_of(cell, at, empty, one);
        sig.bind(&mut c, Written::None, "access", access);
        let (cell, at, by, one) = (
            sig.var(&mut c, "T"),
            sig.var(&mut c, "at"),
            c.b.global(c.heap),
            c.b.whole(),
        );
        let owned = c.call(c.alloc, &[cell, at, by, one]);
        sig.bind(&mut c, Written::None, "alloc", owned);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let ty = sig.function(&mut c, 5, PiClass::Computed);
        let free = c.b.declare("deallocate", ty);

        // The binders the instructions on an array start with: `T`, `n`,
        // `at: Pointer(Array(T, n))` and `cells`, the content of the array.
        let array_at = |c: &mut Cells, sort: SortClass| {
            let mut sig = Sig::default();
            let sort = c.b.sort_of(sort);
            sig.bind(c, Written::None, "T", sort);
            sig.bind(c, Written::Ghost, "n", nat_ty);
            let (cell, n) = (sig.var(c, "T"), sig.var(c, "n"));
            let array = c.b.array(cell, n);
            let at = c.ref_of(array);
            sig.bind(c, Written::None, "at", at);
            sig
        };
        let array_in = |c: &mut Cells, sig: &Sig| {
            let (cell, n) = (sig.var(c, "T"), sig.var(c, "n"));
            c.b.array(cell, n)
        };
        let with_cells = |c: &mut Cells, sig: &mut Sig| {
            let array = array_in(c, sig);
            let held = c.content_of(array);
            sig.bind(c, Written::None, "cells", held);
        };
        let access_in = |c: &mut Cells, sig: &Sig, part: Option<&str>| {
            let array = array_in(c, sig);
            let (at, held) = (sig.var(c, "at"), sig.var(c, "cells"));
            let part = match part {
                Some(name) => sig.var(c, name),
                None => c.b.whole(),
            };
            c.access_of(array, at, held, part)
        };

        // read_at: function (T: free Type, n, at, cells, part, i: u64, inside,
        //     full, access: Access(at, cells, part)) -> (got: T, access)
        let mut sig = array_at(&mut c, SortClass::Many);
        with_cells(&mut c, &mut sig);
        sig.bind(&mut c, Written::None, "part", part_ty);
        sig.bind(&mut c, Written::None, "i", u64_ty);
        sig.bind(&mut c, Written::Ghost, "inside", unit_ty);
        sig.bind(&mut c, Written::Ghost, "full", unit_ty);
        let access = access_in(&mut c, &sig, Some("part"));
        sig.bind(&mut c, Written::None, "access", access);
        let cell = sig.var(&mut c, "T");
        sig.bind(&mut c, Written::None, "got", cell);
        let access = access_in(&mut c, &sig, Some("part"));
        sig.bind(&mut c, Written::None, "access", access);
        let ty = sig.function(&mut c, 9, PiClass::Computed);
        let read_at = c.b.declare("read_at", ty);

        // index: function (T: linear Type, n, at, i: u64, within) -> (cell:
        //     Pointer(T))
        let mut sig = array_at(&mut c, SortClass::One);
        sig.bind(&mut c, Written::None, "i", u64_ty);
        sig.bind(&mut c, Written::Ghost, "within", unit_ty);
        let cell = sig.var(&mut c, "T");
        let at = c.ref_of(cell);
        sig.bind(&mut c, Written::None, "cell", at);
        let ty = sig.function(&mut c, 5, PiClass::Computed);
        let index = c.b.declare("index", ty);

        // Result = type (T: Type, E: Type) { Ok(value: T), Error(error: E) }
        let (sort, other) = (c.b.sort(), c.b.sort());
        let (value_ty, error_ty) = (c.b.erased("T", sort), c.b.erased("E", other));
        let result = c.b.declare_type("Result", &[value_ty, error_ty], &[]);
        let under = c.b.var(1);
        let value = c.b.written(Written::None, "value", under);
        let ok = c.b.declare_ctor(result, "Ok", &[value], &[]);
        let under = c.b.var(0);
        let failed = c.b.written(Written::None, "error", under);
        let error = c.b.declare_ctor(result, "Error", &[failed], &[]);

        // nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural
        let nat_of = c.b.nat_of_integers(nat_ty);

        // `(name: Pointer(Array(T, natural(count))), access: Access(name, .Uninitialized),
        // alloc: Allocation(name))`, or without the last, under `T` and `count`.
        let counted = |c: &mut Cells, outer: &Sig, name: &str, owned: bool| {
            let mut sig = outer.clone();
            let first = sig.binders.len();
            let array = |c: &mut Cells, sig: &Sig| {
                let (cell, count) = (sig.var(c, "T"), sig.var(c, "count"));
                let len = c.b.nat_of(nat_of, count);
                c.b.array(cell, len)
            };
            let of = array(c, &sig);
            let at = c.ref_of(of);
            sig.bind(c, Written::None, name, at);
            let (of, at, one) = (array(c, &sig), sig.var(c, name), c.b.whole());
            let empty = c.uninit_of(of);
            let access = c.access_of(of, at, empty, one);
            sig.bind(c, Written::None, "access", access);
            if owned {
                let (of, at, by, one) = (
                    array(c, &sig),
                    sig.var(c, name),
                    c.b.global(c.heap),
                    c.b.whole(),
                );
                let alloc = c.call(c.alloc, &[of, at, by, one]);
                sig.bind(c, Written::None, "alloc", alloc);
            }
            c.b.tuple_ty(&sig.binders[first..])
        };
        // `Allocation(Array(T, n), at)`.
        let alloc_in = |c: &mut Cells, sig: &Sig| {
            let array = array_in(c, sig);
            let (at, by, one) = (sig.var(c, "at"), c.b.global(c.heap), c.b.whole());
            c.call(c.alloc, &[array, at, by, one])
        };

        // allocate_array: function (T: linear Type, state: Heap, count: u64)
        //     -> (state, made: Option((at, access, alloc)))
        let mut sig = Sig::default();
        let one = c.b.sort_of(SortClass::One);
        sig.bind(&mut c, Written::None, "T", one);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        sig.bind(&mut c, Written::None, "count", u64_ty);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let given = counted(&mut c, &sig, "at", true);
        let head = c.b.type_con(option);
        let made = c.b.app(head, &[given]);
        sig.bind(&mut c, Written::None, "made", made);
        let ty = sig.function(&mut c, 3, PiClass::Computed);
        let alloc_array = c.b.declare("allocate_array", ty);

        // resize_array: function (T: linear Type, n, state: Heap, at, cells,
        //     count: u64, spare, access: Access(at, cells), alloc: Allocation(at))
        //     -> (state, made: Result((to, access, alloc), (access, alloc)))
        let mut sig = array_at(&mut c, SortClass::One);
        sig.binders.pop();
        sig.names.0.pop();
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let array = array_in(&mut c, &sig);
        let at = c.ref_of(array);
        sig.bind(&mut c, Written::None, "at", at);
        with_cells(&mut c, &mut sig);
        sig.bind(&mut c, Written::None, "count", u64_ty);
        sig.bind(&mut c, Written::Ghost, "spare", unit_ty);
        let access = access_in(&mut c, &sig, None);
        sig.bind(&mut c, Written::None, "access", access);
        let owned = alloc_in(&mut c, &sig);
        sig.bind(&mut c, Written::None, "alloc", owned);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let moved = counted(&mut c, &sig, "to", true);
        let kept = {
            let mut inner = sig.clone();
            let first = inner.binders.len();
            let access = access_in(&mut c, &inner, None);
            inner.bind(&mut c, Written::None, "access", access);
            let owned = alloc_in(&mut c, &inner);
            inner.bind(&mut c, Written::None, "alloc", owned);
            c.b.tuple_ty(&inner.binders[first..])
        };
        let head = c.b.type_con(result);
        let made = c.b.app(head, &[moved, kept]);
        sig.bind(&mut c, Written::None, "made", made);
        let ty = sig.function(&mut c, 9, PiClass::Computed);
        let resize_array = c.b.declare("resize_array", ty);

        // deallocate_array: function (T: linear Type, n, state: Heap, at, access:
        //     Access(at, .Uninitialized), alloc: Allocation(at)) -> (state)
        let mut sig = array_at(&mut c, SortClass::One);
        sig.binders.pop();
        sig.names.0.pop();
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let array = array_in(&mut c, &sig);
        let at = c.ref_of(array);
        sig.bind(&mut c, Written::None, "at", at);
        let (array, at, one) = (array_in(&mut c, &sig), sig.var(&mut c, "at"), c.b.whole());
        let empty = c.uninit_of(array);
        let access = c.access_of(array, at, empty, one);
        sig.bind(&mut c, Written::None, "access", access);
        let owned = alloc_in(&mut c, &sig);
        sig.bind(&mut c, Written::None, "alloc", owned);
        sig.bind(&mut c, Written::None, "state", heap_ty);
        let ty = sig.function(&mut c, 6, PiClass::Computed);
        let free_array = c.b.declare("deallocate_array", ty);

        // deallocate_libc: function (T: linear Type, at: Pointer(T), access: Access(at,
        //     .Uninitialized), alloc: Allocation(at)) -> Unit
        let mut sig = Sig::default();
        let one = c.b.sort_of(SortClass::One);
        sig.bind(&mut c, Written::None, "T", one);
        let cell = sig.var(&mut c, "T");
        let at = c.ref_of(cell);
        sig.bind(&mut c, Written::None, "at", at);
        let (cell, at, one) = (sig.var(&mut c, "T"), sig.var(&mut c, "at"), c.b.whole());
        let empty = c.uninit_of(cell);
        let access = c.access_of(cell, at, empty, one);
        sig.bind(&mut c, Written::None, "access", access);
        let (cell, at, by, one) = (
            sig.var(&mut c, "T"),
            sig.var(&mut c, "at"),
            c.b.global(c.heap),
            c.b.whole(),
        );
        let owned = c.call(c.alloc, &[cell, at, by, one]);
        sig.bind(&mut c, Written::None, "alloc", owned);
        let ty = c.b.pi(&sig.binders, unit_ty);
        let free_libc = c.b.declare("deallocate_libc", ty);

        // move_array: function (T: linear Type, n, count: u64, same, cells,
        //     source, target, from: Access(source, cells), to:
        //     Access(target, cells)) -> (from, to)
        let mut sig = array_at(&mut c, SortClass::One);
        sig.binders.pop();
        sig.names.0.pop();
        sig.bind(&mut c, Written::None, "count", u64_ty);
        sig.bind(&mut c, Written::Ghost, "same", unit_ty);
        with_cells(&mut c, &mut sig);
        for name in ["source", "target"] {
            let array = array_in(&mut c, &sig);
            let at = c.ref_of(array);
            sig.bind(&mut c, Written::None, name, at);
        }
        let at_name = |c: &mut Cells, sig: &Sig, at: &str| {
            let array = array_in(c, sig);
            let (at, held, one) = (sig.var(c, at), sig.var(c, "cells"), c.b.whole());
            c.access_of(array, at, held, one)
        };
        for _ in 0..2 {
            let from = at_name(&mut c, &sig, "source");
            sig.bind(&mut c, Written::None, "from", from);
            let to = at_name(&mut c, &sig, "target");
            sig.bind(&mut c, Written::None, "to", to);
        }
        let ty = sig.function(&mut c, 9, PiClass::Computed);
        let move_array = c.b.declare("move_array", ty);

        // alloca: function (T: linear Type, count: u64) -> (at, access)
        let mut sig = Sig::default();
        let one = c.b.sort_of(SortClass::One);
        sig.bind(&mut c, Written::None, "T", one);
        sig.bind(&mut c, Written::None, "count", u64_ty);
        let result_ty = counted(&mut c, &sig, "at", false);
        let ty = c.b.pi(&sig.binders, result_ty);
        let alloca = c.b.declare("alloca", ty);

        // write_at: function (T: linear Type, n, at, cells, i: u64, inside,
        //     empty, access: Access(at, cells), value: T) -> (access)
        let mut sig = array_at(&mut c, SortClass::One);
        with_cells(&mut c, &mut sig);
        sig.bind(&mut c, Written::None, "i", u64_ty);
        sig.bind(&mut c, Written::Ghost, "inside", unit_ty);
        sig.bind(&mut c, Written::Ghost, "empty", unit_ty);
        let access = access_in(&mut c, &sig, None);
        sig.bind(&mut c, Written::None, "access", access);
        let cell = sig.var(&mut c, "T");
        sig.bind(&mut c, Written::None, "value", cell);
        let access = access_in(&mut c, &sig, None);
        sig.bind(&mut c, Written::None, "access", access);
        let ty = sig.function(&mut c, 9, PiClass::Computed);
        let write_at = c.b.declare("write_at", ty);

        // move_out_at: function (T: linear Type, n, at, cells, i: u64, inside,
        //     full, access: Access(at, cells)) -> (got: T, access)
        let mut sig = array_at(&mut c, SortClass::One);
        with_cells(&mut c, &mut sig);
        sig.bind(&mut c, Written::None, "i", u64_ty);
        sig.bind(&mut c, Written::Ghost, "inside", unit_ty);
        sig.bind(&mut c, Written::Ghost, "full", unit_ty);
        let access = access_in(&mut c, &sig, None);
        sig.bind(&mut c, Written::None, "access", access);
        let cell = sig.var(&mut c, "T");
        sig.bind(&mut c, Written::None, "got", cell);
        let access = access_in(&mut c, &sig, None);
        sig.bind(&mut c, Written::None, "access", access);
        let ty = sig.function(&mut c, 8, PiClass::Computed);
        let move_out_at = c.b.declare("move_out_at", ty);

        // slice: function (T: linear Type, n, at, from: u64, count: u64, fits)
        //     -> (piece: Pointer(Array(T, natural(count))))
        let mut sig = array_at(&mut c, SortClass::One);
        sig.bind(&mut c, Written::None, "from", u64_ty);
        sig.bind(&mut c, Written::None, "count", u64_ty);
        sig.bind(&mut c, Written::Ghost, "fits", unit_ty);
        let (cell, count) = (sig.var(&mut c, "T"), sig.var(&mut c, "count"));
        let len = c.b.nat_of(nat_of, count);
        let array = c.b.array(cell, len);
        let piece = c.ref_of(array);
        sig.bind(&mut c, Written::None, "piece", piece);
        let ty = sig.function(&mut c, 6, PiClass::Computed);
        let slice = c.b.declare("slice", ty);

        // exit: function (host: Host(.Nil), status: u64) -> (done: List(Event),
        //     host: Host(done)), the result `main` gives back
        let mut sig = Sig::default();
        sig.bind(&mut c, Written::None, "host", host_ty);
        sig.bind(&mut c, Written::None, "status", u64_ty);
        sig.bind(&mut c, Written::None, "done", events_ty);
        let done = sig.var(&mut c, "done");
        let head = c.b.global(host);
        let at_done = c.b.app(head, &[done]);
        sig.bind(&mut c, Written::None, "host", at_done);
        let ty = sig.function(&mut c, 2, PiClass::Computed);
        let exit = c.b.declare("exit", ty);

        let mut sig = Sig::default();
        let sort = c.b.sort();
        sig.bind(&mut c, Written::None, "T", sort);
        let cell = sig.var(&mut c, "T");
        let at = c.ref_of(cell);
        sig.bind(&mut c, Written::None, "at", at);
        let cell = sig.var(&mut c, "T");
        let held = c.content_of(cell);
        sig.bind(&mut c, Written::None, "content", held);
        let sort = c.b.sort();
        sig.bind(&mut c, Written::None, "U", sort);
        let other = sig.var(&mut c, "U");
        let to = c.ref_of(other);
        sig.bind(&mut c, Written::None, "to", to);
        let (cell, at, held, one) = (
            sig.var(&mut c, "T"),
            sig.var(&mut c, "at"),
            sig.var(&mut c, "content"),
            c.b.whole(),
        );
        let access = c.access_of(cell, at, held, one);
        sig.bind(&mut c, Written::None, "access", access);
        let (other, to, one) = (sig.var(&mut c, "U"), sig.var(&mut c, "to"), c.b.whole());
        let empty = c.uninit_of(other);
        let access = c.access_of(other, to, empty, one);
        sig.bind(&mut c, Written::None, "access", access);
        let ty = sig.function(&mut c, 6, PiClass::Tracked);
        let recast = c.b.declare("recast", ty);

        // puts: function (host: Host(.Nil), text: Pointer(Text), bytes: ghost Text, part,
        //     read: Access(text, bytes, part)) -> (host: Host(.Nil), read)
        let mut sig = Sig::default();
        sig.bind(&mut c, Written::None, "host", host_ty);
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
        sig.bind(&mut c, Written::None, "host", host_ty);
        let given = read(&mut c, &sig);
        sig.bind(&mut c, Written::None, "read", given);
        let ty = sig.function(&mut c, 5, PiClass::Computed);
        let puts = c.b.declare("puts", ty);

        let mut sig = Sig::default();
        let sort = c.b.sort();
        sig.bind(&mut c, Written::None, "T", sort);
        let cell = sig.var(&mut c, "T");
        let at = c.ref_of(cell);
        sig.bind(&mut c, Written::None, "at", at);
        let cell = sig.var(&mut c, "T");
        let held = c.content_of(cell);
        sig.bind(&mut c, Written::None, "content", held);
        sig.bind(&mut c, Written::None, "part", part_ty);
        let (cell, at, held, part) = (
            sig.var(&mut c, "T"),
            sig.var(&mut c, "at"),
            sig.var(&mut c, "content"),
            sig.var(&mut c, "part"),
        );
        let access = c.access_of(cell, at, held, part);
        sig.bind(&mut c, Written::None, "access", access);
        let ty = c.b.pi_of(&sig.binders, unit_ty, PiClass::Tracked);
        let discard = c.b.declare("discard", ty);

        let dec = c.b.declare_type_of("Decision", &[], &[], Some(Class::Many));
        let yes = c.b.declare_ctor(dec, "Yes", &[], &[]);
        let no = c.b.declare_ctor(dec, "No", &[], &[]);
        let dec_ty = c.b.type_con(dec);
        let keys = |c: &mut Cells| {
            let (sign_ty, width_ty) = (c.b.type_con(sign), c.b.type_con(width));
            let mut sign = c.b.written(Written::None, "sign", sign_ty);
            let mut width = c.b.written(Written::None, "width", width_ty);
            sign.key = true;
            width.key = true;
            vec![sign, width]
        };
        let mut binders = keys(&mut c);
        binders.push(c.b.written(Written::None, "a", u64_ty));
        binders.push(c.b.written(Written::None, "b", u64_ty));
        let ty = c.b.pi(&binders, dec_ty);
        let lt = c.b.declare("decide_fixed_integer_less", ty);
        let mut binders = keys(&mut c);
        binders.push(c.b.written(Written::None, "a", u64_ty));
        binders.push(c.b.written(Written::None, "b", u64_ty));
        binders.push(c.b.written(Written::Ghost, "fits", unit_ty));
        let ty = c.b.pi(&binders, u64_ty);
        let add = c.b.declare("fixed_integer_sum", ty);

        let builtins = c.b.signature.builtins_mut();
        // With no `Equal` known to the checker a branch of a `match` states no
        // hypothesis (`lang.md` 2.6), so a test writes its branches bare.
        builtins.clear(Known::PreludeEqual);
        builtins.set(Known::EffectsHost, Found::Global(host));
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::MemoryWriteAt, Found::Global(write_at));
        builtins.set(Known::MemoryMoveOutAt, Found::Global(move_out_at));
        builtins.set(Known::MemorySlice, Found::Global(slice));
        builtins.set(Known::MemoryAlloca, Found::Global(alloca));
        builtins.set(Known::MemoryReadAt, Found::Global(read_at));
        builtins.set(Known::MemoryIndex, Found::Global(index));

        World {
            c,
            point,
            point_of,
            option,
            none,
            some,
            heap_ty,
            host_ty,
            host_former: host,
            events_ty,
            nil_events,
            alloc,
            free,
            read_at,
            index,
            result,
            ok,
            error,
            nat: nat_of,
            alloc_array,
            resize_array,
            free_array,
            free_libc,
            move_array,
            alloca,
            write_at,
            move_out_at,
            slice,
            exit,
            recast,
            puts,
            discard,
            dec,
            yes,
            no,
            unsigned,
            w64,
            lt,
            add,
            defined: BTreeMap::new(),
        }
    }

    fn ty(&mut self, id: TypeConId) -> TermId {
        self.c.b.type_con(id)
    }

    /// `.Point(x, y)`.
    fn point_at(&mut self, x: TermId, y: TermId) -> TermId {
        let head = self.c.b.ctor(self.point_of);
        self.c.b.app(head, &[x, y])
    }

    /// `Option(ty)`.
    fn option_of(&mut self, ty: TermId) -> TermId {
        let head = self.c.b.type_con(self.option);
        self.c.b.app(head, &[ty])
    }

    /// `Array(u64, 4)`, the array of the tests.
    fn four_words(&mut self) -> TermId {
        let four = self.c.b.nat_lit(4);
        self.c.b.array(self.c.u64_ty, four)
    }

    /// `.Unit`, what stands for a fact whose type is the simplest that
    /// checks.
    fn fact(&mut self) -> TermId {
        self.c.b.ctor(self.c.unit_of)
    }

    /// `.Unsigned` and `.Bits64`, the keys a call on two `u64` gives.
    fn keys(&mut self) -> [TermId; 2] {
        [self.c.b.ctor(self.unsigned), self.c.b.ctor(self.w64)]
    }

    /// `a + b`: a call of `fixed_integer_sum` at the keys of `u64`, whose proof is
    /// `fits`.
    fn sum(&mut self, a: TermId, b: TermId, fits: TermId) -> TermId {
        let [sign, width] = self.keys();
        self.c.call(self.add, &[sign, width, a, b, fits])
    }

    /// `x + 1`.
    fn next(&mut self, x: TermId, fits: TermId) -> TermId {
        let one = self.c.b.u64_lit(1);
        self.sum(x, one, fits)
    }

    /// `a < b`: a call of `lt` at the keys of `u64`.
    fn less(&mut self, a: TermId, b: TermId) -> TermId {
        let [sign, width] = self.keys();
        self.c.call(self.lt, &[sign, width, a, b])
    }

    /// Runs `work` on a context that holds what the builder holds, and puts
    /// it back.
    fn with_cx<R>(&mut self, work: impl FnOnce(&mut Cx, &mut LevelGraph) -> R) -> R {
        let region = Region::new();
        let mut levels = self.c.b.level_graph();
        let before = levels.level_count();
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
}

// ---- a definition written statement by statement -------------------------------

/// The body of a definition as a block reads: its parameters, then one
/// binding for each statement.
#[derive(Clone, Default)]
struct Body {
    names: Names,
    /// The type of each name in scope, under the names before it.
    types: Vec<TermId>,
    params: Vec<Binder>,
    /// Each binding: its name, its type and its value.
    lets: Vec<(String, TermId, TermId)>,
}

impl World {
    /// A variable in scope, by its name.
    fn v(&mut self, body: &Body, name: &str) -> TermId {
        body.names.var(&mut self.c, name)
    }

    /// A field of a variable in scope, by its number.
    fn field(&mut self, body: &Body, name: &str, field: u32) -> TermId {
        let base = self.v(body, name);
        self.c.b.proj(base, field, "_")
    }

    /// One more parameter.
    fn param(&mut self, body: &mut Body, written: Written, name: &str, ty: TermId) {
        body.params.push(self.c.b.written(written, name, ty));
        body.names.push(name);
        body.types.push(ty);
    }

    /// The type the core finds for a term that stands where the body has
    /// got to, written back as a term of that scope.
    fn type_in(&mut self, body: &Body, term: TermId) -> TermId {
        let types = body.types.clone();
        ok(self.with_cx(|cx, levels| {
            let mut locals = Locals::new(cx.region());
            for ty in &types {
                let env = *locals.env();
                locals.push_bound(eval(cx, &env, *ty)?);
            }
            let found = type_of(cx, levels, &mut locals, term)?;
            quote(cx, locals.depth(), &found, QuoteMode::Folded)
        }))
    }

    /// One more statement: `name = value;`, with the type the core finds
    /// for the value.
    fn bind(&mut self, body: &mut Body, name: &str, value: TermId) {
        let ty = self.type_in(body, value);
        body.lets.push((name.to_string(), ty, value));
        body.names.push(name);
        body.types.push(ty);
    }

    /// The statements of a body around its value. The parameters are not
    /// bound: the body of a branch is closed so.
    fn close(&mut self, body: &Body, value: TermId) -> TermId {
        let mut term = value;
        for (bound, ty, value) in body.lets.iter().rev() {
            term = self.c.b.let_in(bound, *ty, *value, term);
        }
        term
    }

    /// The body of a branch of a `match` written where `body` has got to,
    /// with one more name in scope for each field.
    fn branch(&mut self, body: &Body, fields: &[(&str, TermId)]) -> Body {
        let mut inner = Body {
            lets: Vec::new(),
            ..body.clone()
        };
        for (name, ty) in fields {
            inner.names.push(name);
            inner.types.push(*ty);
        }
        inner
    }

    /// Ends the body with its value and defines `name`, of the type
    /// `function (params) -> result`.
    fn define(&mut self, name: &str, body: Body, result: TermId, value: TermId) -> GlobalId {
        let ty = self.c.b.pi(&body.params, result);
        let id = self.declare(name, ty);
        self.set_body(id, body, value);
        id
    }

    /// Declares a definition whose body is given later, so that the body
    /// may name it.
    fn declare(&mut self, name: &str, ty: TermId) -> GlobalId {
        let id = self
            .c
            .b
            .declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def);
        self.defined.insert(id, format!("hand.{name}"));
        id
    }

    fn set_body(&mut self, id: GlobalId, body: Body, value: TermId) {
        let term = self.close(&body, value);
        let lam = self.c.b.lam(&body.params, term);
        self.c
            .b
            .signature
            .set_global_body(id, lam)
            .expect("a body set once");
    }

    /// A tuple type of these fields, each of a type closed over the fields
    /// before it, and the tuple of these values.
    fn tuple_of(&mut self, fields: &[(&str, TermId)], values: &[TermId]) -> (TermId, TermId) {
        let binders: Vec<Binder> = fields
            .iter()
            .map(|(name, ty)| self.c.b.written(Written::None, name, *ty))
            .collect();
        let ty = self.c.b.tuple_ty(&binders);
        (ty, self.c.b.tuple(ty, values))
    }

    // ---- statements a test writes often --------------------------------------------

    /// `cell = Cell(ty)`: a local with an address.
    fn local(&mut self, body: &mut Body, name: &str, ty: TermId) {
        let cell = self.c.b.cell_of(ty);
        self.bind(body, name, cell);
    }

    /// `name = write(ty, at, access, value)`.
    fn write(
        &mut self,
        body: &mut Body,
        name: &str,
        ty: TermId,
        (at, access): (TermId, TermId),
        value: TermId,
    ) {
        let wrote = self.c.call(self.c.write, &[ty, at, access, value]);
        self.bind(body, name, wrote);
    }

    /// `name = read(ty, at, .Initialized(value), 1, .Full(value), access)`.
    fn read(
        &mut self,
        body: &mut Body,
        name: &str,
        ty: TermId,
        (at, access): (TermId, TermId),
        value: TermId,
    ) {
        let (held, one, full) = (
            self.c.init_of(ty, value),
            self.c.b.whole(),
            self.c.full_proof(ty, value),
        );
        let read = self.c.call(self.c.read, &[ty, at, held, one, full, access]);
        self.bind(body, name, read);
    }

    /// `name = End(cell.frame, access)`.
    fn end(&mut self, body: &mut Body, name: &str, cell: &str, access: TermId) {
        let frame = self.field(body, cell, CELL_FRAME);
        let end = self.c.b.end(frame, access);
        self.bind(body, name, end);
    }

    // ---- the program ----------------------------------------------------------------

    /// Counts every global as the checker does, which has to accept each,
    /// then lowers what the roots reach.
    fn lower(self, roots: &[GlobalId]) -> Program {
        let entries = Entries {
            roots,
            ..Entries::default()
        };
        match self.lowered(entries) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }

    /// The same, from `main`: the program it stands at the root of.
    fn lower_main(self, main: GlobalId) -> Program {
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        match self.lowered(entries) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }

    /// Counts every global as the checker does, which has to accept each,
    /// then lowers what the entries name, for the target of this machine.
    fn lowered(mut self, entries: Entries<'_>) -> Result<(Program, Vec<DataId>), Vec<LowerError>> {
        let region = Region::new();
        // A declaration is one of the library, in the module that declares
        // it there, and is that name of the table of the library.
        let b = &mut self.c.b;
        let library: Vec<(GlobalId, String)> = (0..b.signature.global_count())
            .map(GlobalId::new)
            .filter(|id| !self.defined.contains_key(id))
            .filter_map(|id| Some((id, library_name(&b.text(b.signature.global(id)?.name)))))
            .collect();
        for (id, name) in &library {
            b.note_known(*id, name);
        }
        let mut levels = self.c.b.level_graph();
        let mut cx = self.c.b.take_cx(&region);
        let mut info = CheckInfo::default();
        let mut errors: Vec<(GlobalId, Vec<CheckError>)> = Vec::new();
        let no_size =
            |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
        for id in (0..cx.signature().global_count()).map(GlobalId::new) {
            ok(fill_actions(&mut cx, &mut info, &[id]));
            // What the optimizer is told, as the passes write it (`lang.md` 5).
            lus_elab::alias::fill_alias(cx.store(), cx.signature(), &mut info, &[id]);
            errors.extend(ok(check_group(
                &mut cx,
                &mut levels,
                &mut info,
                &[id],
                &no_size,
            )));
        }
        for (id, found) in &errors {
            assert!(found.is_empty(), "{:?}: {found:#?}", self.defined.get(id));
        }
        let b = &self.c.b;
        let names = |name: Name| b.text(name);
        let defined = self.defined.clone();
        let texts: Vec<(GlobalId, String)> = (0..cx.signature().global_count())
            .map(GlobalId::new)
            .filter_map(|id| Some((id, b.text(cx.signature().global(id)?.name))))
            .collect();
        let global_name = move |id: GlobalId| match defined.get(&id) {
            Some(name) => name.clone(),
            None => texts
                .iter()
                .find(|(found, _)| *found == id)
                .map(|(_, text)| library_name(text))
                .unwrap_or_default(),
        };
        let checked = Checked::assumed(cx.signature());
        lower_entries(
            &mut cx,
            &mut levels,
            &checked,
            &info,
            &names,
            &global_name,
            entries,
            target(),
        )
    }
}

/// The qualified name of a declaration of the library a test makes, by the
/// text of its name: the module that declares it there, then the text.
fn library_name(text: &str) -> String {
    match text {
        "puts" | "exit" | "Host" | "Text" => format!("effects.{text}"),
        "natural" | "FixedInteger" | "decide_fixed_integer_less" | "fixed_integer_sum" => {
            format!("fixed_integers.{text}")
        }
        _ => format!("memory.{text}"),
    }
}

/// The target a program is lowered for: this machine's, so that `clang`
/// builds what the interpreter ran.
fn target() -> Target {
    Target::host().unwrap_or(Target::Arm64Apple)
}

// ---- what a program is --------------------------------------------------------------

/// The function of a definition a test wrote.
fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
    let name = format!("hand_d{name}");
    program
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| {
            let names: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
            panic!("no function {name} among {names:?}")
        })
}

fn function_id(program: &Program, name: &str) -> FuncId {
    let name = format!("hand_d{name}");
    let index = program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    FuncId::new(index as u32)
}

/// Every instruction of one function.
fn ops_of(function: &Function) -> Vec<Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter())
        .map(|inst| inst.op.clone())
        .collect()
}

/// How many instructions of a function are of a kind.
fn count(function: &Function, is: impl Fn(&Op) -> bool) -> usize {
    ops_of(function).iter().filter(|op| is(op)).count()
}

fn is_load(op: &Op) -> bool {
    matches!(op, Op::Load { .. })
}

fn is_store(op: &Op) -> bool {
    matches!(op, Op::Store { .. })
}

fn is_slot(op: &Op) -> bool {
    matches!(op, Op::Slot(_))
}

/// What a root gives for these words, and what it printed, run by the
/// interpreter, which checks every fact a proof gave.
fn ran(program: &Program, name: &str, args: &[u64]) -> (Vec<RunValue>, String) {
    let (results, output, _) = ran_to_the_end(program, name, args);
    (results, output)
}

/// The same, with the status the run ended with.
fn ran_to_the_end(program: &Program, name: &str, args: &[u64]) -> (Vec<RunValue>, String, i32) {
    let args: Vec<RunValue> = args.iter().map(|arg| RunValue::I64(*arg)).collect();
    let (results, outcome) = run_function(
        program,
        Target::Arm64Apple,
        function_id(program, name),
        &args,
        Steps::DEFAULT,
        Strict::Yes,
    )
    .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    (
        results,
        String::from_utf8_lossy(&outcome.output).into_owned(),
        outcome.exit,
    )
}

fn words(values: &[u64]) -> Vec<RunValue> {
    values.iter().map(|value| RunValue::I64(*value)).collect()
}

/// The lines of one function of a module of LLVM, from its `define` to its
/// `}`.
fn llvm_lines(program: &Program, name: &str) -> Vec<String> {
    let module = match emit(program, Target::Arm64Apple, EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    let head = format!("@f.hand_d{name}(");
    let lines: Vec<String> = module
        .lines()
        .skip_while(|line| !(line.starts_with("define") && line.contains(&head)))
        .take_while(|line| *line != "}")
        .map(str::to_string)
        .collect();
    assert!(!lines.is_empty(), "no function {name} in:\n{module}");
    lines
}

// ---- the cell of a local ----------------------------------------------------------

/// `keep = function (x: u64) -> u64`: a local with an address, written
/// through its address, read through it, and ended.
fn keep(w: &mut World) -> GlobalId {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    w.param(&mut body, Written::None, "x", u64_ty);
    w.local(&mut body, "cell", u64_ty);
    let (at, access, x) = (
        w.field(&body, "cell", CELL_AT),
        w.field(&body, "cell", CELL_ACCESS),
        w.v(&body, "x"),
    );
    w.write(&mut body, "wrote", u64_ty, (at, access), x);
    let (at, access, x) = (
        w.field(&body, "cell", CELL_AT),
        w.field(&body, "wrote", 0),
        w.v(&body, "x"),
    );
    w.read(&mut body, "got", u64_ty, (at, access), x);
    let access = w.field(&body, "got", 2);
    w.end(&mut body, "done", "cell", access);
    let value = w.field(&body, "got", 0);
    w.define("keep", body, u64_ty, value)
}

#[test]
fn a_local_with_an_address_is_a_slot_written_by_a_store_and_read_by_a_load() {
    with_big_stack(|| {
        let mut w = World::new();
        let keep = keep(&mut w);
        let program = w.lower(&[keep]);
        let found = function(&program, "keep");
        // The cell is the slot, its address the slot's; the access, the
        // frame mark and the end of the cell are nothing.
        assert_eq!(
            ops_of(found)
                .iter()
                .filter(|op| is_slot(op))
                .collect::<Vec<_>>(),
            vec![&Op::Slot(Lay::Leaf(Ty::I64))]
        );
        assert_eq!(count(found, is_store), 1);
        assert_eq!(count(found, is_load), 1);
        assert_eq!(ops_of(found).len(), 3, "{:?}", ops_of(found));
        assert_eq!(ran(&program, "keep", &[7]).0, words(&[7]));
    });
}

#[test]
fn a_read_is_one_load_and_a_write_one_store_in_llvm() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // get = function (at: Pointer(u64), held: ghost u64, part, access) ->
        //     (got: u64, access)
        let mut body = Body::default();
        let at = w.c.ref_of(u64_ty);
        w.param(&mut body, Written::None, "at", at);
        w.param(&mut body, Written::Ghost, "held", u64_ty);
        w.param(&mut body, Written::None, "part", w.c.part_ty);
        let (at, held, part) = (w.v(&body, "at"), w.v(&body, "held"), w.v(&body, "part"));
        let content = w.c.init_of(u64_ty, held);
        let access = w.c.access_of(u64_ty, at, content, part);
        w.param(&mut body, Written::None, "access", access);
        let (at, held, part, access) = (
            w.v(&body, "at"),
            w.v(&body, "held"),
            w.v(&body, "part"),
            w.v(&body, "access"),
        );
        let (content, full) = (w.c.init_of(u64_ty, held), w.c.full_proof(u64_ty, held));
        let read =
            w.c.call(w.c.read, &[u64_ty, at, content, part, full, access]);
        // The result is what the read gives, as its type reads under the
        // parameters.
        let result = w.type_in(&body, read);
        w.bind(&mut body, "got", read);
        let value = w.v(&body, "got");
        let get = w.define("get", body, result, value);

        // put = function (at: Pointer(u64), access: Access(at, .Uninitialized), value:
        //     u64) -> (access: Access(at, value))
        let mut body = Body::default();
        let at = w.c.ref_of(u64_ty);
        w.param(&mut body, Written::None, "at", at);
        let (at, empty, one) = (w.v(&body, "at"), w.c.uninit_of(u64_ty), w.c.b.whole());
        let access = w.c.access_of(u64_ty, at, empty, one);
        w.param(&mut body, Written::None, "access", access);
        w.param(&mut body, Written::None, "value", u64_ty);
        let (at, access, value) = (w.v(&body, "at"), w.v(&body, "access"), w.v(&body, "value"));
        let wrote = w.c.call(w.c.write, &[u64_ty, at, access, value]);
        let result = w.type_in(&body, wrote);
        w.bind(&mut body, "wrote", wrote);
        let value = w.v(&body, "wrote");
        let put = w.define("put", body, result, value);

        let program = w.lower(&[get, put]);
        // The token is no parameter: the address alone, and the value.
        let params = |name: &str| -> Vec<Ty> {
            function(&program, name).blocks[0]
                .params
                .iter()
                .map(|(_, ty)| *ty)
                .collect()
        };
        assert_eq!(params("get"), vec![Ty::Ptr]);
        assert_eq!(params("put"), vec![Ty::Ptr, Ty::I64]);
        assert_eq!(function(&program, "put").results, Vec::<Ty>::new());

        let lines = llvm_lines(&program, "get");
        let text = lines.join("\n");
        let loads: Vec<&String> = lines
            .iter()
            .filter(|line| line.contains(" load "))
            .collect();
        assert_eq!(loads.len(), 1, "{text}");
        assert!(loads[0].contains("load i64, ptr %v0"), "{text}");
        assert!(!text.contains("store"), "{text}");
        // The body reads the cell through the address alone, with the
        // access it takes and gives back (`lang.md` 5).
        assert!(
            lines[0].contains("ptr noundef noalias readonly nonnull dereferenceable(8) %v0"),
            "{text}"
        );

        let lines = llvm_lines(&program, "put");
        let text = lines.join("\n");
        let stores: Vec<&String> = lines
            .iter()
            .filter(|line| line.contains("store "))
            .collect();
        assert_eq!(stores.len(), 1, "{text}");
        assert!(stores[0].contains("store i64 %v1, ptr %v0"), "{text}");
        assert!(!text.contains(" load "), "{text}");
        // It writes, so it is not `readonly`.
        assert!(
            lines[0].contains("ptr noundef noalias nonnull dereferenceable(8) %v0"),
            "{text}"
        );
    });
}

#[test]
fn two_locals_are_swapped_through_their_addresses_by_a_function() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // swap = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,
        //     first: Access(a, x), second: Access(b, y))
        //     -> (was_a: u64, was_b: u64, first: Access(a, was_b),
        //         second: Access(b, was_a))
        let mut body = Body::default();
        for name in ["a", "b"] {
            let at = w.c.ref_of(u64_ty);
            w.param(&mut body, Written::None, name, at);
        }
        for name in ["x", "y"] {
            w.param(&mut body, Written::Ghost, name, u64_ty);
        }
        for (name, at, held) in [("first", "a", "x"), ("second", "b", "y")] {
            let (at, held, one) = (w.v(&body, at), w.v(&body, held), w.c.b.whole());
            let content = w.c.init_of(u64_ty, held);
            let access = w.c.access_of(u64_ty, at, content, one);
            w.param(&mut body, Written::None, name, access);
        }
        let mut result = Sig {
            names: body.names.clone(),
            binders: Vec::new(),
        };
        result.bind(&mut w.c, Written::None, "was_a", u64_ty);
        result.bind(&mut w.c, Written::None, "was_b", u64_ty);
        for (name, at, held) in [("first", "a", "was_b"), ("second", "b", "was_a")] {
            let (at, held, one) = (
                result.var(&mut w.c, at),
                result.var(&mut w.c, held),
                w.c.b.whole(),
            );
            let content = w.c.init_of(u64_ty, held);
            let access = w.c.access_of(u64_ty, at, content, one);
            result.bind(&mut w.c, Written::None, name, access);
        }
        let result = w.c.b.tuple_ty(&result.binders);
        for (name, at, held, access) in
            [("was_a", "a", "x", "first"), ("was_b", "b", "y", "second")]
        {
            let (at, access, held) = (w.v(&body, at), w.v(&body, access), w.v(&body, held));
            w.read(&mut body, name, u64_ty, (at, access), held);
        }
        for (name, cell, held, read, value) in [
            ("set_a", "a", "x", "was_a", "was_b"),
            ("set_b", "b", "y", "was_b", "was_a"),
        ] {
            let (at, held, access) = (w.v(&body, cell), w.v(&body, held), w.field(&body, read, 2));
            // Over a content of class `free` a write is `forget` then
            // `write` (`lang.md` 2.10).
            let content = w.c.init_of(u64_ty, held);
            let forgot = w.c.call(w.c.forget, &[u64_ty, at, content, access]);
            let emptied = format!("{name}_empty");
            w.bind(&mut body, &emptied, forgot);
            let (at, access, value) = (
                w.v(&body, cell),
                w.field(&body, &emptied, 0),
                w.field(&body, value, 0),
            );
            let set = w.c.call(w.c.write, &[u64_ty, at, access, value]);
            w.bind(&mut body, name, set);
        }
        let values = [
            w.field(&body, "was_a", 0),
            w.field(&body, "was_b", 0),
            w.field(&body, "set_a", 0),
            w.field(&body, "set_b", 0),
        ];
        let value = w.c.b.tuple(result, &values);
        let swap = w.define("swap", body, result, value);

        // swapped = function (p: u64, q: u64) -> (p: u64, q: u64): two
        // locals with an address, swapped, and read again.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "p", u64_ty);
        w.param(&mut body, Written::None, "q", u64_ty);
        for (cell, wrote, value) in [("one", "wrote_one", "p"), ("two", "wrote_two", "q")] {
            w.local(&mut body, cell, u64_ty);
            let (at, access, value) = (
                w.field(&body, cell, CELL_AT),
                w.field(&body, cell, CELL_ACCESS),
                w.v(&body, value),
            );
            w.write(&mut body, wrote, u64_ty, (at, access), value);
        }
        let args = [
            w.field(&body, "one", CELL_AT),
            w.field(&body, "two", CELL_AT),
            w.v(&body, "p"),
            w.v(&body, "q"),
            w.field(&body, "wrote_one", 0),
            w.field(&body, "wrote_two", 0),
        ];
        let call = w.c.call(swap, &args);
        w.bind(&mut body, "swapped", call);
        for (name, cell, access, held, done) in [
            ("got_one", "one", 2, 1, "done_one"),
            ("got_two", "two", 3, 0, "done_two"),
        ] {
            let (at, access, held) = (
                w.field(&body, cell, CELL_AT),
                w.field(&body, "swapped", access),
                w.field(&body, "swapped", held),
            );
            w.read(&mut body, name, u64_ty, (at, access), held);
            let access = w.field(&body, name, 2);
            w.end(&mut body, done, cell, access);
        }
        let values = [w.field(&body, "got_one", 0), w.field(&body, "got_two", 0)];
        let (result, value) = w.tuple_of(&[("p", u64_ty), ("q", u64_ty)], &values);
        let swapped = w.define("swapped", body, result, value);

        let program = w.lower(&[swapped]);
        // `swap` takes the two addresses and nothing else: two loads, two
        // stores.
        let swap = function(&program, "swap");
        let params: Vec<Ty> = swap.blocks[0].params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(params, vec![Ty::Ptr, Ty::Ptr]);
        assert_eq!(count(swap, is_load), 2);
        assert_eq!(count(swap, is_store), 2);
        assert_eq!(ops_of(swap).len(), 4);
        assert_eq!(count(function(&program, "swapped"), is_slot), 2);
        assert_eq!(ran(&program, "swapped", &[3, 4]).0, words(&[4, 3]));
    });
}

// ---- a record in a cell -------------------------------------------------------------

#[test]
fn a_field_of_a_record_in_a_local_is_written_through_its_address_and_the_record_read_whole() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, point) = (w.c.u64_ty, w.ty(w.point));
        // moved = function (a: u64, b: u64, c: u64) -> Point: a local
        // `Point(a, b)` whose `y` is written with `c` through `p.y.pointer`.
        let mut body = Body::default();
        for name in ["a", "b", "c"] {
            w.param(&mut body, Written::None, name, u64_ty);
        }
        w.local(&mut body, "cell", point);
        let (at, access, a, b) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "cell", CELL_ACCESS),
            w.v(&body, "a"),
            w.v(&body, "b"),
        );
        let first = w.point_at(a, b);
        w.write(&mut body, "wrote", point, (at, access), first);
        let access = w.field(&body, "wrote", 0);
        let cut = w.c.b.cut(access);
        w.bind(&mut body, "pieces", cut);
        // mut p.y = c;
        let (at, b, access) = (
            w.field(&body, "cell", CELL_AT),
            w.v(&body, "b"),
            w.field(&body, "pieces", 1),
        );
        let (y, content) = (w.c.b.field_ref(at, 1, "y"), w.c.init_of(u64_ty, b));
        // Over a content of class `free` a write is `forget` then `write`
        // (`lang.md` 2.10).
        let forgot = w.c.call(w.c.forget, &[u64_ty, y, content, access]);
        w.bind(&mut body, "forgot_y", forgot);
        let (at, access, c) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "forgot_y", 0),
            w.v(&body, "c"),
        );
        let y = w.c.b.field_ref(at, 1, "y");
        let set = w.c.call(w.c.write, &[u64_ty, y, access, c]);
        w.bind(&mut body, "set_y", set);
        let (a, c) = (w.v(&body, "a"), w.v(&body, "c"));
        let second = w.point_at(a, c);
        let (content, shell, x, y) = (
            w.c.init_of(point, second),
            w.field(&body, "pieces", 2),
            w.field(&body, "pieces", 0),
            w.field(&body, "set_y", 0),
        );
        let mend = w.c.b.mend(content, shell, &[x, y]);
        w.bind(&mut body, "whole", mend);
        let (at, access, a, c) = (
            w.field(&body, "cell", CELL_AT),
            w.v(&body, "whole"),
            w.v(&body, "a"),
            w.v(&body, "c"),
        );
        let second = w.point_at(a, c);
        w.read(&mut body, "got", point, (at, access), second);
        let access = w.field(&body, "got", 2);
        w.end(&mut body, "done", "cell", access);
        let value = w.field(&body, "got", 0);
        let moved = w.define("moved", body, point, value);

        let program = w.lower(&[moved]);
        let found = function(&program, "moved");
        let ops = ops_of(found);
        // The slot holds the struct of the record, and the address of `y`
        // is the address of the slot plus the offset of the field.
        let Some(Op::Slot(Lay::Struct(of))) = ops.iter().find(|op| is_slot(op)) else {
            panic!("no slot of a struct in {ops:?}");
        };
        let layouts = Layouts::new(&program, Target::Arm64Apple).expect("a layout");
        let size = layouts.of_lay(Lay::Struct(*of)).map(|found| found.size);
        assert_eq!(size, Some(16));
        // The record written whole is a store of each leaf, the field one
        // store, and the record read whole a load of each leaf.
        assert_eq!(count(found, is_store), 3, "{ops:?}");
        assert_eq!(count(found, is_load), 2, "{ops:?}");
        let to_y = |op: &Op| matches!(op, Op::FieldAddr { of: at, field: 1, .. } if at == of);
        assert_eq!(count(found, to_y), 3, "{ops:?}");
        assert_eq!(ran(&program, "moved", &[1, 2, 9]).0, words(&[1, 9]));
    });
}

#[test]
fn the_cut_and_the_mend_of_a_record_emit_no_instruction() {
    with_big_stack(|| {
        let mut w = World::new();
        let point = w.ty(w.point);
        // again = function (p: Pointer(Point), held: ghost Point, access:
        //     Access(p, held)) -> (access: Access(p, held)): the access is
        // cut by field and mended as it was.
        let mut body = Body::default();
        let at = w.c.ref_of(point);
        w.param(&mut body, Written::None, "p", at);
        w.param(&mut body, Written::Ghost, "held", point);
        let (p, held, one) = (w.v(&body, "p"), w.v(&body, "held"), w.c.b.whole());
        let content = w.c.init_of(point, held);
        let access = w.c.access_of(point, p, content, one);
        w.param(&mut body, Written::None, "access", access);
        let result = {
            let (p, held, one) = (w.v(&body, "p"), w.v(&body, "held"), w.c.b.whole());
            let content = w.c.init_of(point, held);
            let access = w.c.access_of(point, p, content, one);
            let field = w.c.b.written(Written::None, "access", access);
            w.c.b.tuple_ty(&[field])
        };
        let access = w.v(&body, "access");
        let cut = w.c.b.cut(access);
        w.bind(&mut body, "pieces", cut);
        let held = w.v(&body, "held");
        let (content, shell, x, y) = (
            w.c.init_of(point, held),
            w.field(&body, "pieces", 2),
            w.field(&body, "pieces", 0),
            w.field(&body, "pieces", 1),
        );
        let mend = w.c.b.mend(content, shell, &[x, y]);
        w.bind(&mut body, "whole", mend);
        // The type of the result stands under the parameters; the value
        // under the statements too.
        let whole = w.v(&body, "whole");
        let value = {
            let (p, held, one) = (w.v(&body, "p"), w.v(&body, "held"), w.c.b.whole());
            let content = w.c.init_of(point, held);
            let access = w.c.access_of(point, p, content, one);
            let field = w.c.b.written(Written::None, "access", access);
            let ty = w.c.b.tuple_ty(&[field]);
            w.c.b.tuple(ty, &[whole])
        };
        let again = w.define("again", body, result, value);
        let program = w.lower(&[again]);
        let found = function(&program, "again");
        assert_eq!(ops_of(found), Vec::<Op>::new());
        assert_eq!(found.blocks.len(), 1);
        assert_eq!(found.blocks[0].end, End::Return(Vec::new()));
    });
}

#[test]
fn a_record_with_an_erased_field_before_its_last_keeps_its_own_fields_in_a_cell() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, point, host_ty) = (w.c.u64_ty, w.ty(w.point), w.host_ty);
        // Keyed = (k: ghost u64, v: Point): the marks of a value with parameters
        // of its type left out, and a record all the same, since its last
        // field is not named `self` (`lang.md` 2.3 and 2.10). `v` is its
        // field 1, and the one field of its struct.
        let keyed = {
            let k = w.c.b.written(Written::Ghost, "k", u64_ty);
            let v = w.c.b.written(Written::None, "v", point);
            w.c.b.tuple_ty(&[k, v])
        };
        // moved = function (a: u64, b: u64, c: u64) -> Point: a local
        // `(k = a, v = Point(a, b))` whose `v.y` is written with `c` through
        // its address, and whose `v` is then read through its own.
        let mut body = Body::default();
        for name in ["a", "b", "c"] {
            w.param(&mut body, Written::None, name, u64_ty);
        }
        w.local(&mut body, "cell", keyed);
        let (at, access, a, b) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "cell", CELL_ACCESS),
            w.v(&body, "a"),
            w.v(&body, "b"),
        );
        let first = w.point_at(a, b);
        let first = w.c.b.tuple(keyed, &[a, first]);
        w.write(&mut body, "wrote", keyed, (at, access), first);
        let access = w.field(&body, "wrote", 0);
        let cut = w.c.b.cut(access);
        w.bind(&mut body, "pieces", cut);
        // The erased `k` is kept by the shell: the one piece is `v`.
        let access = w.field(&body, "pieces", 0);
        let cut = w.c.b.cut(access);
        w.bind(&mut body, "inner", cut);
        // mut cell.v.y = c;
        let (at, b, access) = (
            w.field(&body, "cell", CELL_AT),
            w.v(&body, "b"),
            w.field(&body, "inner", 1),
        );
        let v = w.c.b.field_ref(at, 1, "v");
        let (y, content) = (w.c.b.field_ref(v, 1, "y"), w.c.init_of(u64_ty, b));
        // Over a content of class `free` a write is `forget` then `write`
        // (`lang.md` 2.10).
        let forgot = w.c.call(w.c.forget, &[u64_ty, y, content, access]);
        w.bind(&mut body, "forgot_y", forgot);
        let (at, access, c) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "forgot_y", 0),
            w.v(&body, "c"),
        );
        let v = w.c.b.field_ref(at, 1, "v");
        let y = w.c.b.field_ref(v, 1, "y");
        let set = w.c.call(w.c.write, &[u64_ty, y, access, c]);
        w.bind(&mut body, "set_y", set);
        let (a, c) = (w.v(&body, "a"), w.v(&body, "c"));
        let second = w.point_at(a, c);
        let (content, shell, x, y) = (
            w.c.init_of(point, second),
            w.field(&body, "inner", 2),
            w.field(&body, "inner", 0),
            w.field(&body, "set_y", 0),
        );
        let mend = w.c.b.mend(content, shell, &[x, y]);
        w.bind(&mut body, "mended", mend);
        // got = cell.v;
        let (at, access, a, c) = (
            w.field(&body, "cell", CELL_AT),
            w.v(&body, "mended"),
            w.v(&body, "a"),
            w.v(&body, "c"),
        );
        let (v, second) = (w.c.b.field_ref(at, 1, "v"), w.point_at(a, c));
        w.read(&mut body, "got", point, (v, access), second);
        let (a, c) = (w.v(&body, "a"), w.v(&body, "c"));
        let second = w.point_at(a, c);
        let second = w.c.b.tuple(keyed, &[a, second]);
        let (content, shell, v) = (
            w.c.init_of(keyed, second),
            w.field(&body, "pieces", 1),
            w.field(&body, "got", 2),
        );
        let mend = w.c.b.mend(content, shell, &[v]);
        w.bind(&mut body, "whole", mend);
        let access = w.v(&body, "whole");
        w.end(&mut body, "done", "cell", access);
        let value = w.field(&body, "got", 0);
        let moved = w.define("moved", body, point, value);

        // main = function (host: Host(.Nil)) -> (host: Host(_)) { exit(status = moved(1, 2, 9).y) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let (head, one, two, nine) = (
            w.c.b.global(moved),
            w.c.b.u64_lit(1),
            w.c.b.u64_lit(2),
            w.c.b.u64_lit(9),
        );
        let call = w.c.b.app(head, &[one, two, nine]);
        w.bind(&mut body, "p", call);
        let (host, status) = (w.v(&body, "host"), w.field(&body, "p", 1));
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        let found = function(&program, "moved");
        let ops = ops_of(found);
        // The slot holds the struct of the record, whose one field is the
        // struct of the `Point`.
        let Some(Op::Slot(Lay::Struct(of))) = ops.iter().find(|op| is_slot(op)) else {
            panic!("no slot of a struct in {ops:?}");
        };
        let fields = &program.layout(*of).expect("a struct").fields;
        let [Lay::Struct(inside)] = fields.as_slice() else {
            panic!("the record holds {fields:?}");
        };
        // The address of `v` is field 0 of the record, and the address of
        // `v.y` field 1 of the `Point` there: once for the write and once
        // for the read of `v` whole, which loads its two leaves.
        let to_v = |op: &Op| matches!(op, Op::FieldAddr { of: at, field: 0, .. } if at == of);
        let to_y = |op: &Op| matches!(op, Op::FieldAddr { of: at, field: 1, .. } if at == inside);
        assert!(count(found, to_v) >= 2, "{ops:?}");
        assert!(count(found, to_y) >= 2, "{ops:?}");
        assert_eq!(count(found, is_load), 2, "{ops:?}");
        assert_eq!(ran(&program, "moved", &[1, 2, 9]).0, words(&[1, 9]));
        assert_eq!(ran_whole(&program, "keyed_record"), "exit 9\n");
    });
}

// ---- an array in a cell -------------------------------------------------------------

#[test]
fn an_array_in_a_local_is_filled_at_an_index_and_read_at_another() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // filled = function (i: u64, j: u64, v: u64, u: u64) -> u64: a
        // local `Array(u64, 4)`, `v` written at `i`, `u` at `j`, and the
        // cell at `i` read.
        let mut body = Body::default();
        for name in ["i", "j", "v", "u"] {
            w.param(&mut body, Written::None, name, u64_ty);
        }
        let array = w.four_words();
        w.local(&mut body, "cell", array);
        let mut access = w.field(&body, "cell", CELL_ACCESS);
        for (name, i, value) in [("first", "i", "v"), ("second", "j", "u")] {
            let args = [
                u64_ty,
                w.c.b.nat_lit(4),
                w.field(&body, "cell", CELL_AT),
                w.c.uninit_of(array),
                w.v(&body, i),
                w.fact(),
                w.fact(),
                access,
                w.v(&body, value),
            ];
            let set = w.c.call(w.write_at, &args);
            w.bind(&mut body, name, set);
            access = w.field(&body, name, 0);
        }
        let args = [
            u64_ty,
            w.c.b.nat_lit(4),
            w.field(&body, "cell", CELL_AT),
            w.c.uninit_of(array),
            w.c.b.whole(),
            w.v(&body, "i"),
            w.fact(),
            w.fact(),
            access,
        ];
        let read = w.c.call(w.read_at, &args);
        w.bind(&mut body, "got", read);
        let access = w.field(&body, "got", 1);
        w.end(&mut body, "done", "cell", access);
        let value = w.field(&body, "got", 0);
        let filled = w.define("filled", body, u64_ty, value);

        // task_cell_from_bytes_is_itself = function (at: Pointer(Array(u64, 4)), i: u64) -> (cell:
        //     Pointer(u64)): `x[i].pointer`, an addition.
        let mut body = Body::default();
        let at = w.c.ref_of(array);
        w.param(&mut body, Written::None, "at", at);
        w.param(&mut body, Written::None, "i", u64_ty);
        let args = [
            u64_ty,
            w.c.b.nat_lit(4),
            w.v(&body, "at"),
            w.v(&body, "i"),
            w.fact(),
        ];
        let value = w.c.call(w.index, &args);
        let result = w.type_in(&body, value);
        let nth = w.define("nth", body, result, value);

        let program = w.lower(&[filled, nth]);
        let found = function(&program, "filled");
        let ops = ops_of(found);
        assert!(
            ops.contains(&Op::Slot(Lay::array(Lay::Leaf(Ty::I64), 4))),
            "{ops:?}"
        );
        // Each is at the address of the slot and the index times the size
        // of a cell, in bounds.
        let cells = |op: &Op| matches!(op, Op::ElemAddr { of, in_bounds: true, .. } if *of == Lay::Leaf(Ty::I64));
        assert_eq!(count(found, cells), 3, "{ops:?}");
        assert_eq!(count(found, is_store), 2, "{ops:?}");
        assert_eq!(count(found, is_load), 1, "{ops:?}");
        assert_eq!(ops.len(), 7, "{ops:?}");
        assert_eq!(ran(&program, "filled", &[1, 3, 42, 7]).0, words(&[42]));
        assert_eq!(ran(&program, "filled", &[3, 0, 5, 6]).0, words(&[5]));
        let found = function(&program, "nth");
        assert_eq!(ops_of(found).len(), 1);
        assert_eq!(count(found, cells), 1);
    });
}

// ---- the allocator --------------------------------------------------------------------

/// `(at: Pointer(ty), access: Access(at, .Uninitialized), alloc: Allocation(at))`, what
/// `allocate` gives under `.Some`, for a closed `ty`.
fn owned(w: &mut World, ty: TermId) -> TermId {
    let mut sig = Sig::default();
    let at = w.c.ref_of(ty);
    sig.bind(&mut w.c, Written::None, "at", at);
    let (at, empty, one) = (sig.var(&mut w.c, "at"), w.c.uninit_of(ty), w.c.b.whole());
    let access = w.c.access_of(ty, at, empty, one);
    sig.bind(&mut w.c, Written::None, "access", access);
    let (at, by, one) = (
        sig.var(&mut w.c, "at"),
        w.c.b.global(w.c.heap),
        w.c.b.whole(),
    );
    let alloc = w.c.call(w.c.alloc, &[ty, at, by, one]);
    sig.bind(&mut w.c, Written::None, "alloc", alloc);
    w.c.b.tuple_ty(&sig.binders)
}

#[test]
fn a_cell_is_allocated_written_read_and_freed() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, heap_ty) = (w.c.u64_ty, w.heap_ty);
        // boxed = function (heap: Heap, x: u64) -> (heap: Heap, got: u64)
        let mut body = Body::default();
        w.param(&mut body, Written::None, "heap", heap_ty);
        w.param(&mut body, Written::None, "x", u64_ty);
        let heap = w.v(&body, "heap");
        let made = w.c.call(w.alloc, &[u64_ty, heap]);
        w.bind(&mut body, "made", made);
        let fields = [("heap", heap_ty), ("got", u64_ty)];
        let result = w.tuple_of(&fields, &[]).0;

        // .None: nothing was allocated.
        let (heap, zero) = (w.field(&body, "made", 0), w.c.b.u64_lit(0));
        let none = w.tuple_of(&fields, &[heap, zero]).1;

        // .Some(cell): the cell is written, read and freed.
        let cell_ty = owned(&mut w, u64_ty);
        let mut some = w.branch(&body, &[("cell", cell_ty)]);
        let (at, access, x) = (
            w.field(&some, "cell", 0),
            w.field(&some, "cell", 1),
            w.v(&some, "x"),
        );
        w.write(&mut some, "wrote", u64_ty, (at, access), x);
        let (at, access, x) = (
            w.field(&some, "cell", 0),
            w.field(&some, "wrote", 0),
            w.v(&some, "x"),
        );
        w.read(&mut some, "got", u64_ty, (at, access), x);
        let (at, x, access) = (
            w.field(&some, "cell", 0),
            w.v(&some, "x"),
            w.field(&some, "got", 2),
        );
        let content = w.c.init_of(u64_ty, x);
        let forgot = w.c.call(w.c.forget, &[u64_ty, at, content, access]);
        w.bind(&mut some, "forgot", forgot);
        let args = [
            u64_ty,
            w.field(&some, "made", 0),
            w.field(&some, "cell", 0),
            w.field(&some, "forgot", 0),
            w.field(&some, "cell", 2),
        ];
        let freed = w.c.call(w.free, &args);
        w.bind(&mut some, "freed", freed);
        let (heap, got) = (w.field(&some, "freed", 0), w.field(&some, "got", 0));
        let value = w.tuple_of(&fields, &[heap, got]).1;
        let some = w.close(&some, value);

        let scrutinee = w.field(&body, "made", 1);
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: none,
            },
            Arm {
                ctor: Some(w.some),
                names: &["cell"],
                body: some,
            },
        ];
        let option = w.option;
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "made", result, &arms, None);
        let boxed = w.define("boxed", body, result, value);

        let program = w.lower(&[boxed]);
        let found = function(&program, "boxed");
        // The heap is a token: the function takes the word alone, and what
        // `allocate` gives is one word, the address or zero.
        let params: Vec<Ty> = found.blocks[0].params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(params, vec![Ty::I64]);
        assert_eq!(found.results, vec![Ty::I64]);
        let symbols: Vec<&str> = program
            .symbols
            .iter()
            .map(|symbol| symbol.name.as_str())
            .collect();
        assert_eq!(symbols, vec!["malloc", "free"]);
        assert_eq!(count(found, is_store), 1);
        assert_eq!(count(found, is_load), 1);
        let made = program
            .variants
            .iter()
            .find(|variant| variant.name.starts_with("Option"))
            .expect("the variant of what `allocate` gives");
        assert_eq!(made.niche(), Some(1));
        // The interpreter refuses a block that is read after it is freed
        // and counts what is left allocated.
        assert_eq!(ran(&program, "boxed", &[11]).0, words(&[11]));
    });
}

// ---- one word ------------------------------------------------------------------------

#[test]
fn an_option_of_a_ref_is_one_word_and_none_is_null() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let at = w.c.ref_of(u64_ty);
        let maybe = w.option_of(at);
        // found = function (at: Pointer(u64)) -> Option(Pointer(u64)) { .Some(at) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "at", at);
        let (head, of, at) = (w.c.b.ctor(w.some), w.c.ref_of(u64_ty), w.v(&body, "at"));
        let value = w.c.b.app(head, &[of, at]);
        let found = w.define("found", body, maybe, value);
        // missing = function (x: u64) -> Option(Pointer(u64)) { .None }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let (head, of) = (w.c.b.ctor(w.none), w.c.ref_of(u64_ty));
        let value = w.c.b.app(head, &[of]);
        let missing = w.define("missing", body, maybe, value);

        let program = w.lower(&[found, missing]);
        let [Ty::Variant(id)] = function(&program, "found").results.as_slice() else {
            panic!("an option that is not one variant");
        };
        let variant = program.variant(*id).expect("the variant of the option");
        assert_eq!(variant.niche(), Some(1));
        let layouts = Layouts::new(&program, Target::Arm64Apple).expect("a layout");
        let size = layouts
            .of_lay(Lay::Leaf(Ty::Variant(*id)))
            .map(|found| (found.size, found.align));
        assert_eq!(size, Some((8, 8)));
        // In LLVM the option is the address, and `.None` the null one.
        let lines = llvm_lines(&program, "missing");
        assert!(
            lines[0].contains("define") && lines[0].contains(" ptr @"),
            "{lines:?}"
        );
        assert!(
            lines.iter().any(|line| line.trim() == "ret ptr null"),
            "{lines:?}"
        );
        let lines = llvm_lines(&program, "found");
        assert!(
            lines.iter().any(|line| line.trim() == "ret ptr %v0"),
            "{lines:?}"
        );
        let (results, _) = ran(&program, "missing", &[0]);
        assert!(
            matches!(results.as_slice(), [RunValue::Variant { ctor: 0, fields, .. }] if fields.is_empty()),
            "{results:?}"
        );
    });
}

// ---- an address outlives its cell -------------------------------------------------------

#[test]
fn a_function_gives_back_the_address_of_its_local_and_the_caller_does_not_use_it() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // gone = function (x: u64) -> (at: Pointer(u64), got: u64): the address
        // of a local whose cell has ended.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        w.local(&mut body, "cell", u64_ty);
        let (at, access, x) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "cell", CELL_ACCESS),
            w.v(&body, "x"),
        );
        w.write(&mut body, "wrote", u64_ty, (at, access), x);
        let (at, access, x) = (
            w.field(&body, "cell", CELL_AT),
            w.field(&body, "wrote", 0),
            w.v(&body, "x"),
        );
        w.read(&mut body, "got", u64_ty, (at, access), x);
        let access = w.field(&body, "got", 2);
        w.end(&mut body, "done", "cell", access);
        let at_ty = w.c.ref_of(u64_ty);
        let values = [w.field(&body, "cell", CELL_AT), w.field(&body, "got", 0)];
        let fields = [("at", at_ty), ("got", u64_ty)];
        let (result, value) = w.tuple_of(&fields, &values);
        let gone = w.define("gone", body, result, value);

        // caller = function (x: u64) -> u64 { gone(x).got }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let x = w.v(&body, "x");
        let call = w.c.call(gone, &[x]);
        w.bind(&mut body, "given", call);
        let value = w.field(&body, "given", 1);
        let caller = w.define("caller", body, u64_ty, value);

        let program = w.lower(&[caller]);
        let found = function(&program, "gone");
        assert_eq!(found.results, vec![Ty::Ptr, Ty::I64]);
        // The address returned is the slot's own.
        let slot = found.blocks[0]
            .insts
            .iter()
            .find(|inst| is_slot(&inst.op))
            .and_then(|inst| inst.results.first().copied())
            .expect("a slot");
        let End::Return(values) = &found.blocks[0].end else {
            panic!("the function does not return");
        };
        assert_eq!(values.first(), Some(&slot));
        assert_eq!(ran(&program, "caller", &[5]).0, words(&[5]));
    });
}

#[test]
fn the_address_of_a_local_is_passed_through_a_tail_call() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let at_ty = w.c.ref_of(u64_ty);
        let turns = w.option_of(u64_ty);
        // turn = function (left: Option(u64), last: Pointer(u64)) -> u64 {
        //     match left { .None { 0 } .Some(value) { x = value; ..
        //     turn(.None, x.pointer) } }
        // }: the cell of `x` has ended before the call, which is a jump.
        let mut params = Body::default();
        w.param(&mut params, Written::None, "left", turns);
        w.param(&mut params, Written::None, "last", at_ty);
        let ty = w.c.b.pi(&params.params, u64_ty);
        let turn = w.declare("turn", ty);

        let none = w.c.b.u64_lit(0);
        let mut some = w.branch(&params, &[("value", u64_ty)]);
        w.local(&mut some, "cell", u64_ty);
        let (at, access, value) = (
            w.field(&some, "cell", CELL_AT),
            w.field(&some, "cell", CELL_ACCESS),
            w.v(&some, "value"),
        );
        w.write(&mut some, "wrote", u64_ty, (at, access), value);
        let (at, value, access) = (
            w.field(&some, "cell", CELL_AT),
            w.v(&some, "value"),
            w.field(&some, "wrote", 0),
        );
        let content = w.c.init_of(u64_ty, value);
        let forgot = w.c.call(w.c.forget, &[u64_ty, at, content, access]);
        w.bind(&mut some, "forgot", forgot);
        let access = w.field(&some, "forgot", 0);
        w.end(&mut some, "done", "cell", access);
        let (head, of, at) = (
            w.c.b.ctor(w.none),
            w.c.u64_ty,
            w.field(&some, "cell", CELL_AT),
        );
        let nothing = w.c.b.app(head, &[of]);
        let again = w.c.call(turn, &[nothing, at]);
        let some = w.close(&some, again);
        let scrutinee = w.v(&params, "left");
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: none,
            },
            Arm {
                ctor: Some(w.some),
                names: &["value"],
                body: some,
            },
        ];
        let option = w.option;
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "left", u64_ty, &arms, None);
        w.set_body(turn, params, value);

        // start = function (x: u64) -> u64: a local of its own, whose
        // address is the first `last`.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        w.local(&mut body, "cell", u64_ty);
        let access = w.field(&body, "cell", CELL_ACCESS);
        w.end(&mut body, "done", "cell", access);
        let (head, of, x, at) = (
            w.c.b.ctor(w.some),
            w.c.u64_ty,
            w.v(&body, "x"),
            w.field(&body, "cell", CELL_AT),
        );
        let first = w.c.b.app(head, &[of, x]);
        let value = w.c.call(turn, &[first, at]);
        let start = w.define("start", body, u64_ty, value);

        let program = w.lower(&[start]);
        let found = function(&program, "turn");
        assert!(found.cycle.is_some());
        let own = function_id(&program, "turn");
        let slot = found
            .blocks
            .iter()
            .flat_map(|block| block.insts.iter())
            .find(|inst| is_slot(&inst.op))
            .and_then(|inst| inst.results.first().copied())
            .expect("a slot");
        // The address of the slot is an argument of the tail call.
        assert!(
            found.blocks.iter().any(|block| matches!(
                &block.end,
                End::TailCall { func, args } if *func == own && args.last() == Some(&slot)
            )),
            "{found:?}"
        );
        assert_eq!(ran(&program, "start", &[9]).0, words(&[0]));
    });
}

// ---- a string literal -------------------------------------------------------------------

#[test]
fn a_string_literal_is_the_address_of_its_bytes_in_static_data() {
    with_big_stack(|| {
        let mut w = World::new();
        let (str_ty, host_ty) = (w.c.str_ty, w.host_ty);
        // say = function (host: Host(.Nil)) -> (host: Host(.Nil)) { puts("hello"); }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let (text, bytes, fact) = (
            w.c.b.str_lit("hello"),
            w.c.b.str_bytes("hello"),
            w.c.b.str_frozen("hello"),
        );
        let held = w.c.init_of(str_ty, bytes);
        let goal = w.c.call(w.c.splits, &[str_ty]);
        let splits = w.c.b.decided(goal);
        let thawed = w.c.call(w.c.thaw, &[str_ty, text, held, splits, fact]);
        w.bind(&mut body, "thawed", thawed);
        let args = [
            w.v(&body, "host"),
            text,
            bytes,
            w.field(&body, "thawed", 0),
            w.field(&body, "thawed", 1),
        ];
        let said = w.c.call(w.puts, &args);
        w.bind(&mut body, "said", said);
        let args = [
            str_ty,
            text,
            held,
            w.field(&body, "thawed", 0),
            w.field(&body, "said", 1),
        ];
        let spare = w.c.call(w.discard, &args);
        w.bind(&mut body, "spare", spare);
        let host = w.field(&body, "said", 0);
        let (result, value) = w.tuple_of(&[("host", host_ty)], &[host]);
        let say = w.define("say", body, result, value);

        let program = w.lower(&[say]);
        // The emitter ends the bytes with a zero byte.
        assert_eq!(program.strings, vec![b"hello".to_vec()]);
        let found = function(&program, "say");
        assert!(found.blocks[0].params.is_empty());
        assert!(
            matches!(
                ops_of(found).as_slice(),
                [Op::ConstString(_), Op::CallSymbol { .. }]
            ),
            "{:?}",
            ops_of(found)
        );
        assert_eq!(ran(&program, "say", &[]).1, "hello\n");
        let module = match emit(&program, Target::Arm64Apple, EmitOptions { facts: true }) {
            Ok(module) => module,
            Err(error) => panic!("the program has no LLVM IR: {error:?}"),
        };
        assert!(module.contains("c\"hello\\00\""), "{module}");
    });
}

// ---- arrays on the heap and on the stack --------------------------------------------------

/// `Array(u64, natural(count))` and `natural(count)`, for a closed count.
fn counted_words(w: &mut World, count: u64) -> (TermId, TermId) {
    let count = w.c.b.u64_lit(count);
    let len = w.c.b.nat_of(w.nat, count);
    (w.c.b.array(w.c.u64_ty, len), len)
}

/// What `allocate_array` gives under `.Some` and `resize_array` under `.Ok`:
/// `(at: Pointer(Array(u64, natural(count))), access, alloc)`.
fn owned_words(w: &mut World, count: u64) -> TermId {
    let array = counted_words(w, count).0;
    owned(w, array)
}

#[test]
fn an_array_on_the_heap_is_allocated_resized_and_freed() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, heap_ty) = (w.c.u64_ty, w.heap_ty);
        // grown = function (heap: Heap, x: u64, y: u64)
        //     -> (heap: Heap, first: u64, last: u64): two cells, `x` in the
        // first, grown to four, `y` in the last, both read, the block freed.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "heap", heap_ty);
        w.param(&mut body, Written::None, "x", u64_ty);
        w.param(&mut body, Written::None, "y", u64_ty);
        let (heap, two) = (w.v(&body, "heap"), w.c.b.u64_lit(2));
        let made = w.c.call(w.alloc_array, &[u64_ty, heap, two]);
        w.bind(&mut body, "made", made);
        let fields = [("heap", heap_ty), ("first", u64_ty), ("last", u64_ty)];
        let result = w.tuple_of(&fields, &[]).0;
        let (two_words, two_len) = counted_words(&mut w, 2);
        let (four_words, four_len) = counted_words(&mut w, 4);

        // No block: nothing to free.
        let (heap, zero, none) = (
            w.field(&body, "made", 0),
            w.c.b.u64_lit(0),
            w.c.b.u64_lit(0),
        );
        let no_block = w.tuple_of(&fields, &[heap, zero, none]).1;

        let small_ty = owned_words(&mut w, 2);
        let mut small = w.branch(&body, &[("small", small_ty)]);
        let args = [
            u64_ty,
            two_len,
            w.field(&small, "small", 0),
            w.c.uninit_of(two_words),
            w.c.b.u64_lit(0),
            w.fact(),
            w.fact(),
            w.field(&small, "small", 1),
            w.v(&small, "x"),
        ];
        let set = w.c.call(w.write_at, &args);
        w.bind(&mut small, "first", set);
        let args = [
            u64_ty,
            two_len,
            w.field(&small, "made", 0),
            w.field(&small, "small", 0),
            w.c.uninit_of(two_words),
            w.c.b.u64_lit(4),
            w.fact(),
            w.field(&small, "first", 0),
            w.field(&small, "small", 2),
        ];
        let resized = w.c.call(w.resize_array, &args);
        w.bind(&mut small, "resized", resized);

        // .Error: the block stays where it was, and is freed there.
        let kept_ty = {
            let mut sig = Sig {
                names: small.names.clone(),
                binders: Vec::new(),
            };
            let (at, empty, one) = (
                w.field(&small, "small", 0),
                w.c.uninit_of(two_words),
                w.c.b.whole(),
            );
            let access = w.c.access_of(two_words, at, empty, one);
            sig.bind(&mut w.c, Written::None, "access", access);
            // Under one more binder, the address of the block is a field of
            // a variable one further out.
            let small_var = sig.var(&mut w.c, "small");
            let (at, by, one) = (
                w.c.b.proj(small_var, 0, "_"),
                w.c.b.global(w.c.heap),
                w.c.b.whole(),
            );
            let alloc = w.c.call(w.c.alloc, &[two_words, at, by, one]);
            sig.bind(&mut w.c, Written::None, "alloc", alloc);
            w.c.b.tuple_ty(&sig.binders)
        };
        let mut kept = w.branch(&small, &[("kept", kept_ty)]);
        let args = [
            u64_ty,
            two_len,
            w.field(&kept, "resized", 0),
            w.field(&kept, "small", 0),
            w.field(&kept, "kept", 0),
            w.field(&kept, "kept", 1),
        ];
        let freed = w.c.call(w.free_array, &args);
        w.bind(&mut kept, "freed", freed);
        let (heap, one, none) = (
            w.field(&kept, "freed", 0),
            w.c.b.u64_lit(1),
            w.c.b.u64_lit(0),
        );
        let value = w.tuple_of(&fields, &[heap, one, none]).1;
        let kept = w.close(&kept, value);

        // .Ok: the block of four cells.
        let large_ty = owned_words(&mut w, 4);
        let mut large = w.branch(&small, &[("large", large_ty)]);
        let args = [
            u64_ty,
            four_len,
            w.field(&large, "large", 0),
            w.c.uninit_of(four_words),
            w.c.b.u64_lit(3),
            w.fact(),
            w.fact(),
            w.field(&large, "large", 1),
            w.v(&large, "y"),
        ];
        let set = w.c.call(w.write_at, &args);
        w.bind(&mut large, "last", set);
        let mut access = w.field(&large, "last", 0);
        for (name, index) in [("got_first", 0), ("got_last", 3)] {
            let args = [
                u64_ty,
                four_len,
                w.field(&large, "large", 0),
                w.c.uninit_of(four_words),
                w.c.b.whole(),
                w.c.b.u64_lit(index),
                w.fact(),
                w.fact(),
                access,
            ];
            let read = w.c.call(w.read_at, &args);
            w.bind(&mut large, name, read);
            access = w.field(&large, name, 1);
        }
        let args = [
            u64_ty,
            four_len,
            w.field(&large, "resized", 0),
            w.field(&large, "large", 0),
            access,
            w.field(&large, "large", 2),
        ];
        let freed = w.c.call(w.free_array, &args);
        w.bind(&mut large, "freed", freed);
        let values = [
            w.field(&large, "freed", 0),
            w.field(&large, "got_first", 0),
            w.field(&large, "got_last", 0),
        ];
        let value = w.tuple_of(&fields, &values).1;
        let large = w.close(&large, value);

        let scrutinee = w.field(&small, "resized", 1);
        let arms = [
            Arm {
                ctor: Some(w.ok),
                names: &["large"],
                body: large,
            },
            Arm {
                ctor: Some(w.error),
                names: &["kept"],
                body: kept,
            },
        ];
        let result_con = w.result;
        let value =
            w.c.b
                .match_full(scrutinee, Some(result_con), "made", result, &arms, None);
        let small = w.close(&small, value);

        let scrutinee = w.field(&body, "made", 1);
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: no_block,
            },
            Arm {
                ctor: Some(w.some),
                names: &["small"],
                body: small,
            },
        ];
        let option = w.option;
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "made", result, &arms, None);
        let grown = w.define("grown", body, result, value);

        let program = w.lower(&[grown]);
        let symbols: Vec<&str> = program
            .symbols
            .iter()
            .map(|symbol| symbol.name.as_str())
            .collect();
        assert_eq!(symbols, vec!["malloc", "realloc", "free"]);
        // What `resize_array` gives is one word: the address, or zero for
        // the error, which holds two tokens and no address.
        let made = program
            .variants
            .iter()
            .find(|variant| variant.name.starts_with("Result"))
            .expect("the variant of what `resize_array` gives");
        assert_eq!(made.niche(), Some(0));
        assert_eq!(ran(&program, "grown", &[5, 8]).0, words(&[5, 8]));
    });
}

#[test]
fn arrays_on_the_stack_are_moved_and_a_range_of_one_is_addressed() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // carried = function (x: u64) -> u64: `x` written in the cell 1 of
        // an array of three on the stack, the array moved to another, and
        // the cell 0 of the range of two cells from 1 moved out.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let (three_words, three_len) = counted_words(&mut w, 3);
        let (two_words, two_len) = counted_words(&mut w, 2);
        for name in ["source", "target"] {
            let three = w.c.b.u64_lit(3);
            let made = w.c.call(w.alloca, &[u64_ty, three]);
            w.bind(&mut body, name, made);
        }
        let args = [
            u64_ty,
            three_len,
            w.field(&body, "source", 0),
            w.c.uninit_of(three_words),
            w.c.b.u64_lit(1),
            w.fact(),
            w.fact(),
            w.field(&body, "source", 1),
            w.v(&body, "x"),
        ];
        let wrote = w.c.call(w.write_at, &args);
        w.bind(&mut body, "wrote", wrote);
        let args = [
            u64_ty,
            three_len,
            w.c.b.u64_lit(3),
            w.fact(),
            w.c.uninit_of(three_words),
            w.field(&body, "source", 0),
            w.field(&body, "target", 0),
            w.field(&body, "wrote", 0),
            w.field(&body, "target", 1),
        ];
        let moved = w.c.call(w.move_array, &args);
        w.bind(&mut body, "moved", moved);
        let args = [
            u64_ty,
            three_len,
            w.field(&body, "target", 0),
            w.c.b.u64_lit(1),
            w.c.b.u64_lit(2),
            w.fact(),
        ];
        let piece = w.c.call(w.slice, &args);
        w.bind(&mut body, "piece", piece);
        // The checker cuts the access to the array by range; here a
        // declaration stands for its moves.
        let args = [
            three_words,
            w.field(&body, "target", 0),
            w.c.uninit_of(three_words),
            two_words,
            w.field(&body, "piece", 0),
            w.field(&body, "moved", 1),
        ];
        let range = w.c.call(w.recast, &args);
        w.bind(&mut body, "range", range);
        let args = [
            u64_ty,
            two_len,
            w.field(&body, "piece", 0),
            w.c.uninit_of(two_words),
            w.c.b.u64_lit(0),
            w.fact(),
            w.fact(),
            w.field(&body, "range", 0),
        ];
        let got = w.c.call(w.move_out_at, &args);
        w.bind(&mut body, "got", got);
        // The cells end with the block: their accesses are given up.
        for (name, ty, at, access) in [
            ("spare_piece", two_words, ("piece", 0), ("got", 1)),
            ("spare_source", three_words, ("source", 0), ("moved", 0)),
        ] {
            let args = [
                ty,
                w.field(&body, at.0, at.1),
                w.c.uninit_of(ty),
                w.c.b.whole(),
                w.field(&body, access.0, access.1),
            ];
            let spare = w.c.call(w.discard, &args);
            w.bind(&mut body, name, spare);
        }
        let value = w.field(&body, "got", 0);
        let carried = w.define("carried", body, u64_ty, value);

        let program = w.lower(&[carried]);
        let found = function(&program, "carried");
        let ops = ops_of(found);
        let stack = |op: &Op| matches!(op, Op::Alloca { of, .. } if *of == Lay::Leaf(Ty::I64));
        assert_eq!(count(found, stack), 2, "{ops:?}");
        let symbols: Vec<&str> = program
            .symbols
            .iter()
            .map(|symbol| symbol.name.as_str())
            .collect();
        assert_eq!(symbols, vec!["memmove"]);
        // The write, the range and the read are each one address at an
        // index, and the read is one load.
        let cells = |op: &Op| {
            matches!(
                op,
                Op::ElemAddr {
                    in_bounds: true,
                    ..
                }
            )
        };
        assert_eq!(count(found, cells), 3, "{ops:?}");
        assert_eq!(count(found, is_store), 1, "{ops:?}");
        assert_eq!(count(found, is_load), 1, "{ops:?}");
        assert_eq!(ran(&program, "carried", &[6]).0, words(&[6]));
    });
}

#[test]
fn a_cell_of_c_is_freed_and_exit_ends_the_run() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, heap_ty, host_ty, unit_ty) = (w.c.u64_ty, w.heap_ty, w.host_ty, w.c.unit_ty);
        // dropped = function (heap: Heap, x: u64) -> (heap: Heap, got: u64)
        let mut body = Body::default();
        w.param(&mut body, Written::None, "heap", heap_ty);
        w.param(&mut body, Written::None, "x", u64_ty);
        let heap = w.v(&body, "heap");
        let made = w.c.call(w.alloc, &[u64_ty, heap]);
        w.bind(&mut body, "made", made);
        let fields = [("heap", heap_ty), ("got", u64_ty)];
        let result = w.tuple_of(&fields, &[]).0;
        let (heap, zero) = (w.field(&body, "made", 0), w.c.b.u64_lit(0));
        let none = w.tuple_of(&fields, &[heap, zero]).1;
        let cell_ty = owned(&mut w, u64_ty);
        let mut some = w.branch(&body, &[("cell", cell_ty)]);
        let args = [
            u64_ty,
            w.field(&some, "cell", 0),
            w.field(&some, "cell", 1),
            w.field(&some, "cell", 2),
        ];
        let freed = w.c.call(w.free_libc, &args);
        some.lets.push(("freed".to_string(), unit_ty, freed));
        some.names.push("freed");
        some.types.push(unit_ty);
        let (heap, x) = (w.field(&some, "made", 0), w.v(&some, "x"));
        let value = w.tuple_of(&fields, &[heap, x]).1;
        let some = w.close(&some, value);
        let scrutinee = w.field(&body, "made", 1);
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: none,
            },
            Arm {
                ctor: Some(w.some),
                names: &["cell"],
                body: some,
            },
        ];
        let option = w.option;
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "made", result, &arms, None);
        let dropped = w.define("dropped", body, result, value);

        // quit = function (host: Host(.Nil), status: u64) -> (host: Host(.Nil))
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.param(&mut body, Written::None, "status", u64_ty);
        let (host, status) = (w.v(&body, "host"), w.v(&body, "status"));
        let value = w.c.call(w.exit, &[host, status]);
        let result = w.type_in(&body, value);
        let quit = w.define("quit", body, result, value);

        let program = w.lower(&[dropped, quit]);
        let symbols: Vec<&str> = program
            .symbols
            .iter()
            .map(|symbol| symbol.name.as_str())
            .collect();
        assert_eq!(symbols, vec!["malloc", "free", "exit"]);
        assert_eq!(ran(&program, "dropped", &[4]).0, words(&[4]));
        let found = function(&program, "quit");
        assert_eq!(found.blocks[0].end, End::Unreachable);
        let (results, _, status) = ran_to_the_end(&program, "quit", &[3]);
        assert!(results.is_empty());
        assert_eq!(status, 3);
    });
}

// ---- a program run whole ------------------------------------------------------------

/// What a run printed and the status it ended with, as one text.
fn transcript(output: &[u8], status: Option<i32>) -> String {
    let mut text = String::from_utf8_lossy(output).into_owned();
    match status {
        Some(status) => text.push_str(&format!("exit {status}\n")),
        None => text.push_str("killed by a signal\n"),
    }
    text
}

/// What the `main` of a program prints and the status it ends with, run by
/// the interpreter, which checks every fact a proof gave.
fn interpreted(program: &Program) -> String {
    let outcome = run_with(program, target(), Steps::DEFAULT, Strict::Yes)
        .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    transcript(&outcome.output, Some(outcome.exit))
}

/// The same of the program `clang` builds from the LLVM IR, at `-O0` and at
/// `-O2`, with the facts of the proofs and without them. A machine with no
/// `clang` fails here with the driver's message.
fn built(program: &Program, name: &str) -> String {
    let clang = match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    };
    let mut found: Option<String> = None;
    for facts in [true, false] {
        let ir = match emit(program, target(), EmitOptions { facts }) {
            Ok(ir) => ir,
            Err(error) => panic!("`{name}` has no LLVM IR: {error:?}"),
        };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let marks = if facts { "facts" } else { "no_facts" };
            let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
                .join("body_tokens")
                .join(name)
                .join(marks)
                .join(opt.name());
            // A stale file of an earlier run would be read as this run's.
            let _ = std::fs::remove_dir_all(&dir);
            if let Err(error) = std::fs::create_dir_all(&dir) {
                panic!("cannot make {}: {error}", dir.display());
            }
            let out = dir.join(name);
            let job = BuildJob {
                ir: &ir,
                link: &[],
                out: out.clone(),
                target: target(),
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("`{name}` at {}: {error}", opt.name());
            }
            let result = match run_built(&out, Duration::from_secs(20)) {
                Ok(result) => result,
                Err(error) => panic!("`{name}` at {}: {error}", opt.name()),
            };
            let text = transcript(&result.stdout, result.status);
            match &found {
                Some(first) => assert_eq!(&text, first, "`{name}` at {} with {marks}", opt.name()),
                None => found = Some(text),
            }
        }
    }
    found.unwrap_or_default()
}

/// What a program prints and ends with, by the interpreter and by the
/// program `clang` builds, which have to agree.
fn ran_whole(program: &Program, name: &str) -> String {
    let text = interpreted(program);
    assert_eq!(built(program, name), text, "`{name}` built by clang");
    text
}

// ---- constants in static data --------------------------------------------------------------

impl World {
    /// `name = value;` at the top level, of the type `ty`: a definition that
    /// is a value in the program, a constant (`lang.md` 2.15).
    fn constant(&mut self, name: &str, ty: TermId, value: TermId) -> GlobalId {
        let id = self.c.b.define(name, ty, value);
        self.defined.insert(id, format!("hand.{name}"));
        id
    }

    /// The parameters of a function that reads a cell of `ty` through its
    /// address: `at: Pointer(ty)`, what the cell holds, erased, and the access
    /// to it. With `index`, the cell is one of an array of `count` cells of
    /// `ty`, and the parameter `i` says which.
    fn reader(&mut self, ty: TermId) -> Body {
        let mut body = Body::default();
        let at = self.c.ref_of(ty);
        self.param(&mut body, Written::None, "at", at);
        self.param(&mut body, Written::Ghost, "held", ty);
        let (at, held, one) = (self.v(&body, "at"), self.v(&body, "held"), self.c.b.whole());
        let held = self.c.init_of(ty, held);
        let access = self.c.access_of(ty, at, held, one);
        self.param(&mut body, Written::None, "access", access);
        body
    }

    /// `got = read(at);` in a function `reader` started, with the access
    /// given up after it: what the cell holds is `got.0`.
    fn read_whole(&mut self, body: &mut Body, ty: TermId) {
        let (at, access, held) = (
            self.v(body, "at"),
            self.v(body, "access"),
            self.v(body, "held"),
        );
        self.read(body, "got", ty, (at, access), held);
        let (at, held, one, access) = (
            self.v(body, "at"),
            self.v(body, "held"),
            self.c.b.whole(),
            self.field(body, "got", 2),
        );
        let held = self.c.init_of(ty, held);
        let spare = self.c.call(self.discard, &[ty, at, held, one, access]);
        self.bind(body, "spare", spare);
    }

    /// Lowers the roots and puts the constants in static data, then adds
    /// `start`, written in the text form, as the `main` of the program.
    /// `start` hands the address of a constant, `data dN`, to the functions
    /// lowered from the core.
    fn with_start(
        self,
        roots: &[GlobalId],
        constants: &[GlobalId],
        start: &str,
    ) -> (Program, Vec<DataId>) {
        let entries = Entries {
            roots,
            constants,
            ..Entries::default()
        };
        let (program, data) = match self.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        let text = format!("{}\n{start}\nmain = start\n", print_program(&program));
        let whole = match parse_program(&text) {
            Ok(whole) => whole,
            Err(errors) => {
                let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
                panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
            }
        };
        if let Err(found) = verify(&whole) {
            let lines: Vec<String> = found.iter().map(|error| error.describe(&whole)).collect();
            panic!("{}\ndoes not verify:\n{text}", lines.join("\n"));
        }
        // What the lowering made is what the text form reads back.
        assert_eq!(whole.data, program.data);
        (whole, data)
    }
}

/// The constant of an id.
fn data_of(program: &Program, id: DataId) -> (&Lay, &[Datum]) {
    let def = program.data(id).expect("the constant");
    (&def.lay, &def.leaves)
}

/// The line of the LLVM IR that defines a constant.
fn llvm_constant(program: &Program, id: DataId) -> String {
    let module = match emit(program, target(), EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    let head = format!("@d.{} = ", id.index());
    module
        .lines()
        .find(|line| line.starts_with(&head))
        .unwrap_or_else(|| panic!("no constant {head} in:\n{module}"))
        .to_string()
}

#[test]
fn the_address_of_a_constant_record_is_read_through() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // Line = type { Line(from: Point, to: Point) }
        let line = w.c.b.declare_type("Line", &[], &[]);
        let point_ty = w.ty(w.point);
        let from = w.c.b.written(Written::None, "from", point_ty);
        let to = w.c.b.written(Written::None, "to", point_ty);
        let line_of = w.c.b.declare_ctor(line, "Line", &[from, to], &[]);
        let line_ty = w.ty(line);

        // seg = .Line(.Point(1, 2), .Point(3, 40)); limit = 4096;
        let (one, two, three, forty) = (
            w.c.b.u64_lit(1),
            w.c.b.u64_lit(2),
            w.c.b.u64_lit(3),
            w.c.b.u64_lit(40),
        );
        let (from, to) = (w.point_at(one, two), w.point_at(three, forty));
        let head = w.c.b.ctor(line_of);
        let value = w.c.b.app(head, &[from, to]);
        let seg = w.constant("seg", line_ty, value);
        let value = w.c.b.u64_lit(4096);
        let limit = w.constant("limit", u64_ty, value);

        // far = function (at: Pointer(Line), held: ghost Line, access) -> u64 { at.deref.to.y }
        let mut body = w.reader(line_ty);
        w.read_whole(&mut body, line_ty);
        let got = w.field(&body, "got", 0);
        let to = w.c.b.proj(got, 1, "to");
        let value = w.c.b.proj(to, 1, "y");
        let far = w.define("far", body, u64_ty, value);
        // word = function (at: Pointer(u64), held: ghost u64, access) -> u64 { at.deref }
        let mut body = w.reader(u64_ty);
        w.read_whole(&mut body, u64_ty);
        let value = w.field(&body, "got", 0);
        let word = w.define("word", body, u64_ty, value);

        let (program, data) = w.with_start(
            &[far, word],
            &[seg, limit],
            "symbol exit(int)
function start() -> () {
b0():
    v0 = data d0
    v1 = call hand_dfar(v0)
    v2 = data d1
    v3 = call hand_dword(v2)
    v4 = const 4000
    v5 = int sub i64 v3, v4
    v6 = int add i64 v1, v5
    callsymbol exit(v6)
    return
}",
        );
        let [seg, limit] = data.as_slice() else {
            panic!("{data:?}");
        };
        // A nested record is its leaves, in the order of its fields.
        let (lay, leaves) = data_of(&program, *seg);
        assert!(matches!(lay, Lay::Struct(_)), "{lay:?}");
        assert_eq!(
            leaves,
            [Datum::I64(1), Datum::I64(2), Datum::I64(3), Datum::I64(40)]
        );
        assert_eq!(
            data_of(&program, *limit),
            (&Lay::Leaf(Ty::I64), &[Datum::I64(4096)][..])
        );
        assert_eq!(
            llvm_constant(&program, *seg),
            "@d.0 = private constant <{ i64, i64, i64, i64 }> \
             <{ i64 1, i64 2, i64 3, i64 40 }>, align 8"
        );
        // The read is a load of each leaf of the record at its offset.
        let found = function(&program, "far");
        assert_eq!(count(found, is_load), 4, "{:?}", ops_of(found));
        assert_eq!(ran_whole(&program, "constant_record"), "exit 136\n");
    });
}

#[test]
fn a_constant_array_of_records_is_read_at_an_index() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let point_ty = w.ty(w.point);
        let three = w.c.b.nat_lit(3);
        let table_ty = w.c.b.array(point_ty, three);
        // table: Array(Point, 3) = [.Point(1, 2), .Point(10, 20), .Point(100, 200)];
        let mut points = Vec::new();
        for (x, y) in [(1, 2), (10, 20), (100, 200)] {
            let (x, y) = (w.c.b.u64_lit(x), w.c.b.u64_lit(y));
            points.push(w.point_at(x, y));
        }
        let value = w.c.b.list(point_ty, &points);
        let table = w.constant("table", table_ty, value);
        // `[a, b]` is a `List` to the checker: List = ghost type (T: Type) {
        // Nil, Prepend(head: T, tail: List(T)) }.
        let sort = w.c.b.sort();
        let param = w.c.b.erased("T", sort);
        let list =
            w.c.b
                .declare_type_of("List", &[param], &[], Some(Class::Zero));
        let nil = w.c.b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = w.c.b.var(0);
        let head = w.c.b.written(Written::None, "head", head_ty);
        let (former, elem) = (w.c.b.type_con(list), w.c.b.var(1));
        let tail_ty = w.c.b.app(former, &[elem]);
        let tail = w.c.b.written(Written::None, "tail", tail_ty);
        let cons = w.c.b.declare_ctor(list, "Prepend", &[head, tail], &[]);
        let builtins = w.c.b.signature.builtins_mut();
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListNil, Found::Ctor(nil));
        builtins.set(Known::PreludeListPrepend, Found::Ctor(cons));

        // second = function (at: Pointer(Array(Point, 3)), i: u64, cells: 0
        //     Content(Array(Point, 3)), access) -> u64 { at[i].y }
        let mut body = Body::default();
        let at = w.c.ref_of(table_ty);
        w.param(&mut body, Written::None, "at", at);
        w.param(&mut body, Written::None, "i", u64_ty);
        let cells = w.c.content_of(table_ty);
        w.param(&mut body, Written::Ghost, "cells", cells);
        let (at, cells, one) = (w.v(&body, "at"), w.v(&body, "cells"), w.c.b.whole());
        let access = w.c.access_of(table_ty, at, cells, one);
        w.param(&mut body, Written::None, "access", access);
        let args = [
            point_ty,
            w.c.b.nat_lit(3),
            w.v(&body, "at"),
            w.v(&body, "cells"),
            w.c.b.whole(),
            w.v(&body, "i"),
            w.fact(),
            w.fact(),
            w.v(&body, "access"),
        ];
        let got = w.c.call(w.read_at, &args);
        w.bind(&mut body, "got", got);
        let args = [
            table_ty,
            w.v(&body, "at"),
            w.v(&body, "cells"),
            w.c.b.whole(),
            w.field(&body, "got", 1),
        ];
        let spare = w.c.call(w.discard, &args);
        w.bind(&mut body, "spare", spare);
        let got = w.field(&body, "got", 0);
        let value = w.c.b.proj(got, 1, "y");
        let second = w.define("second", body, u64_ty, value);

        let (program, data) = w.with_start(
            &[second],
            &[table],
            "symbol exit(int)
function start() -> () {
b0():
    v0 = data d0
    v1 = const 2
    v2 = call hand_dsecond(v0, v1)
    v3 = const 1
    v4 = call hand_dsecond(v0, v3)
    v5 = int add i64 v2, v4
    callsymbol exit(v5)
    return
}",
        );
        let (lay, leaves) = data_of(&program, data[0]);
        let Lay::Array { of, count: 3 } = lay else {
            panic!("{lay:?}");
        };
        assert!(matches!(**of, Lay::Struct(_)), "{of:?}");
        let words: Vec<Datum> = [1, 2, 10, 20, 100, 200].map(Datum::I64).to_vec();
        assert_eq!(leaves, words);
        assert_eq!(ran_whole(&program, "constant_table"), "exit 220\n");
    });
}

#[test]
fn a_constant_holds_the_address_of_another_constant() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, str_ty) = (w.c.u64_ty, w.c.str_ty);
        let text_ty = w.c.ref_of(str_ty);
        // greeting = (text = "hello", count = 7): the address of the bytes of
        // the literal, which are a constant of their own, and a word.
        let (text, count) = (w.c.b.str_lit("hello"), w.c.b.u64_lit(7));
        let (pair_ty, value) = w.tuple_of(&[("text", text_ty), ("count", u64_ty)], &[text, count]);
        let greeting = w.constant("greeting", pair_ty, value);

        // text = function (at: Pointer((text: Pointer(Text), count: u64)), held, access) -> Pointer(Text)
        let mut body = w.reader(pair_ty);
        w.read_whole(&mut body, pair_ty);
        let got = w.field(&body, "got", 0);
        let value = w.c.b.proj(got, 0, "text");
        let text = w.define("text", body, text_ty, value);
        // count = function (at, held, access) -> u64
        let mut body = w.reader(pair_ty);
        w.read_whole(&mut body, pair_ty);
        let got = w.field(&body, "got", 0);
        let value = w.c.b.proj(got, 1, "count");
        let count = w.define("count", body, u64_ty, value);

        let (program, data) = w.with_start(
            &[text, count],
            &[greeting],
            "symbol puts(ptr) -> int
symbol exit(int)
function start() -> () {
b0():
    v0 = data d0
    v1 = call hand_dtext(v0)
    v2 = callsymbol puts(v1)
    v3 = call hand_dcount(v0)
    callsymbol exit(v3)
    return
}",
        );
        assert_eq!(program.strings, vec![b"hello".to_vec()]);
        let (lay, leaves) = data_of(&program, data[0]);
        assert!(matches!(lay, Lay::Struct(_)), "{lay:?}");
        let [Datum::String(id), Datum::I64(7)] = leaves else {
            panic!("{leaves:?}");
        };
        assert_eq!(id.index(), 0);
        assert_eq!(
            llvm_constant(&program, data[0]),
            "@d.0 = private constant <{ ptr, i64 }> <{ ptr @s.0, i64 7 }>, align 8"
        );
        assert_eq!(ran_whole(&program, "constant_address"), "hello\nexit 7\n");
    });
}

#[test]
fn a_constant_option_is_its_one_address_or_its_tag_and_its_field() {
    with_big_stack(|| {
        let mut w = World::new();
        let (u64_ty, str_ty) = (w.c.u64_ty, w.c.str_ty);
        let text_ty = w.c.ref_of(str_ty);
        let maybe_ty = w.option_of(text_ty);
        let count_ty = w.option_of(u64_ty);
        // named = .Some("some"); nameless = .None; five = .Some(5);
        let (head, text) = (w.c.b.ctor(w.some), w.c.b.str_lit("some"));
        let value = w.c.b.app(head, &[text_ty, text]);
        let named = w.constant("named", maybe_ty, value);
        let head = w.c.b.ctor(w.none);
        let value = w.c.b.app(head, &[text_ty]);
        let nameless = w.constant("nameless", maybe_ty, value);
        let (head, five) = (w.c.b.ctor(w.some), w.c.b.u64_lit(5));
        let value = w.c.b.app(head, &[u64_ty, five]);
        let five = w.constant("five", count_ty, value);

        // pick = function (at: Pointer(Option(Pointer(Text))), held, access, other: Pointer(Text)) -> Pointer(Text) {
        //     match at.deref { .None { other } .Some(value) { value } }
        // }
        let mut body = w.reader(maybe_ty);
        w.param(&mut body, Written::None, "other", text_ty);
        w.read_whole(&mut body, maybe_ty);
        let none = w.v(&body, "other");
        let some = {
            let inner = w.branch(&body, &[("value", text_ty)]);
            w.v(&inner, "value")
        };
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: none,
            },
            Arm {
                ctor: Some(w.some),
                names: &["value"],
                body: some,
            },
        ];
        let (scrutinee, option) = (w.field(&body, "got", 0), w.option);
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "got", text_ty, &arms, None);
        let pick = w.define("pick", body, text_ty, value);

        // count = function (at: Pointer(Option(u64)), held, access) -> u64 {
        //     match at.deref { .None { 0 } .Some(value) { value } }
        // }
        let mut body = w.reader(count_ty);
        w.read_whole(&mut body, count_ty);
        let none = w.c.b.u64_lit(0);
        let some = {
            let inner = w.branch(&body, &[("value", u64_ty)]);
            w.v(&inner, "value")
        };
        let arms = [
            Arm {
                ctor: Some(w.none),
                names: &[],
                body: none,
            },
            Arm {
                ctor: Some(w.some),
                names: &["value"],
                body: some,
            },
        ];
        let (scrutinee, option) = (w.field(&body, "got", 0), w.option);
        let value =
            w.c.b
                .match_full(scrutinee, Some(option), "got", u64_ty, &arms, None);
        let count = w.define("count", body, u64_ty, value);

        let (program, data) = w.with_start(
            &[pick, count],
            &[named, nameless, five],
            "symbol puts(ptr) -> int
symbol exit(int)
string s1 = \"none\"
function start() -> () {
b0():
    v0 = string s1
    v1 = data d0
    v2 = call hand_dpick(v1, v0)
    v3 = callsymbol puts(v2)
    v4 = data d1
    v5 = call hand_dpick(v4, v0)
    v6 = callsymbol puts(v5)
    v7 = data d2
    v8 = call hand_dcount(v7)
    callsymbol exit(v8)
    return
}",
        );
        let [named, nameless, five] = data.as_slice() else {
            panic!("{data:?}");
        };
        // `Option(Pointer(Text))` is one word: the address, and zero for `.None`.
        let (lay, leaves) = data_of(&program, *named);
        let Lay::Leaf(Ty::Variant(niche)) = lay else {
            panic!("{lay:?}");
        };
        let def = program.variant(*niche).expect("the variant of the option");
        let holds = def.niche().expect("a niche");
        assert!(
            matches!(leaves, [Datum::Make { ctor, fields, .. }]
                if *ctor == holds && matches!(fields.as_slice(), [Datum::String(_)])),
            "{leaves:?}"
        );
        assert_eq!(
            llvm_constant(&program, *named),
            "@d.0 = private constant <{ ptr }> <{ ptr @s.0 }>, align 8"
        );
        let (_, leaves) = data_of(&program, *nameless);
        assert!(
            matches!(leaves, [Datum::Make { ctor, fields, .. }] if *ctor != holds && fields.is_empty()),
            "{leaves:?}"
        );
        assert_eq!(
            llvm_constant(&program, *nameless),
            "@d.1 = private constant <{ ptr }> <{ ptr null }>, align 8"
        );
        // `Option(u64)` has a tag: the byte of its constructor, then the field
        // at 8.
        let (lay, leaves) = data_of(&program, *five);
        let Lay::Leaf(Ty::Variant(tagged)) = lay else {
            panic!("{lay:?}");
        };
        assert!(
            program
                .variant(*tagged)
                .expect("the variant")
                .niche()
                .is_none()
        );
        assert!(
            matches!(leaves, [Datum::Make { fields, .. }] if fields.as_slice() == [Datum::I64(5)]),
            "{leaves:?}"
        );
        assert_eq!(
            llvm_constant(&program, *five),
            "@d.2 = private constant <{ i8, [7 x i8], i64 }> \
             <{ i8 1, [7 x i8] zeroinitializer, i64 5 }>, align 8"
        );
        assert_eq!(
            ran_whole(&program, "constant_option"),
            "some\nnone\nexit 5\n"
        );
    });
}

#[test]
fn a_constant_holds_the_address_of_a_function() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        // twice = function (x: u64) -> u64 { fixed_integer_sum(x, x) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let (x, again, fits) = (w.v(&body, "x"), w.v(&body, "x"), w.fact());
        let value = w.sum(x, again, fits);
        let twice = w.define("twice", body, u64_ty, value);
        // ops = (step = twice, seed = 21): a code address and a word.
        let x = w.c.b.written(Written::None, "x", u64_ty);
        let step_ty = w.c.b.pi(&[x], u64_ty);
        let (step, seed) = (w.c.b.global(twice), w.c.b.u64_lit(21));
        let (ops_ty, value) = w.tuple_of(&[("step", step_ty), ("seed", u64_ty)], &[step, seed]);
        let ops = w.constant("ops", ops_ty, value);

        // apply = function (at, held, access) -> u64 { got = at.deref; got.step(got.seed) }
        let mut body = w.reader(ops_ty);
        w.read_whole(&mut body, ops_ty);
        let (got, again) = (w.field(&body, "got", 0), w.field(&body, "got", 0));
        let (step, seed) = (w.c.b.proj(got, 0, "step"), w.c.b.proj(again, 1, "seed"));
        let value = w.c.b.app(step, &[seed]);
        let apply = w.define("apply", body, u64_ty, value);

        let (program, data) = w.with_start(
            &[apply],
            &[ops],
            "symbol exit(int)
function start() -> () {
b0():
    v0 = data d0
    v1 = call hand_dapply(v0)
    callsymbol exit(v1)
    return
}",
        );
        // The function the constant names is in the program, though no
        // function lowered from the core calls it by name.
        let step = function_id(&program, "twice");
        assert_eq!(
            data_of(&program, data[0]).1,
            [Datum::Code(step), Datum::I64(21)]
        );
        assert_eq!(
            llvm_constant(&program, data[0]),
            "@d.0 = private constant <{ ptr, i64 }> <{ ptr @f.hand_dtwice, i64 21 }>, align 8"
        );
        assert_eq!(ran_whole(&program, "constant_code"), "exit 42\n");
    });
}

#[test]
fn a_constant_is_in_static_data_once_and_a_function_is_no_constant() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let (three, four) = (w.c.b.u64_lit(3), w.c.b.u64_lit(4));
        let value = w.point_at(three, four);
        let point_ty = w.ty(w.point);
        let origin = w.constant("origin", point_ty, value);
        let entries = Entries {
            constants: &[origin, origin],
            ..Entries::default()
        };
        let (program, data) = match w.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        assert_eq!(data[0], data[1]);
        assert_eq!(program.data.len(), 1);

        let mut w = World::new();
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let value = w.v(&body, "x");
        let same = w.define("same", body, u64_ty, value);
        let entries = Entries {
            constants: &[same],
            ..Entries::default()
        };
        let Err(errors) = w.lowered(entries) else {
            panic!("the lowering gave a program");
        };
        assert!(
            matches!(errors.as_slice(), [LowerError::Internal { .. }]),
            "{errors:?}"
        );
    });
}

// ---- a whole program, from `main` -------------------------------------------------------

impl World {
    /// `(host: Host(.Nil))`, what `main` gives back, and
    /// the tuple of it with nothing done.
    fn host_back(&mut self, host: TermId) -> (TermId, TermId) {
        let (events, nil) = (self.events_ty, self.nil_events);
        let (head, under) = (self.c.b.global(self.host_former), self.c.b.var(0));
        let at_done = self.c.b.app(head, &[under]);
        self.tuple_of(&[("done", events), ("host", at_done)], &[nil, host])
    }

    /// `said = puts(text = "..")` where `body` has got to, with the token of
    /// the literal thawed for it and given up after. The `Host` it takes is
    /// the one in scope under the name `host`, and the one it gives back is
    /// `said.0`.
    fn say(&mut self, body: &mut Body, host: &str, text: &str) {
        let str_ty = self.c.str_ty;
        let (literal, bytes, fact) = (
            self.c.b.str_lit(text),
            self.c.b.str_bytes(text),
            self.c.b.str_frozen(text),
        );
        let held = self.c.init_of(str_ty, bytes);
        let goal = self.c.call(self.c.splits, &[str_ty]);
        let splits = self.c.b.decided(goal);
        let thawed = self
            .c
            .call(self.c.thaw, &[str_ty, literal, held, splits, fact]);
        self.bind(body, "thawed", thawed);
        let args = [
            self.v(body, host),
            literal,
            bytes,
            self.field(body, "thawed", 0),
            self.field(body, "thawed", 1),
        ];
        let said = self.c.call(self.puts, &args);
        self.bind(body, "said", said);
        let args = [
            str_ty,
            literal,
            held,
            self.field(body, "thawed", 0),
            self.field(body, "said", 1),
        ];
        let spare = self.c.call(self.discard, &args);
        self.bind(body, "spare", spare);
    }
}

#[test]
fn main_takes_the_host_prints_a_literal_and_ends_with_status_zero() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        // main = function (host: Host(.Nil)) -> (host: Host(_)) { puts(text = "hello"); }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.say(&mut body, "host", "hello");
        let host = w.field(&body, "said", 0);
        let (result, value) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        // The `Host` is a token: `main` takes nothing and gives nothing.
        let found = function(&program, "main");
        assert_eq!(program.main, Some(function_id(&program, "main")));
        assert!(found.blocks[0].params.is_empty());
        assert!(found.results.is_empty());
        assert_eq!(found.blocks[0].end, End::Return(vec![]));
        assert_eq!(ran_whole(&program, "main_puts"), "hello\nexit 0\n");
    });
}

#[test]
fn main_calls_exit_with_a_status() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        // main = function (host: Host(.Nil)) -> (host: Host(_)) { puts(text = "bye"); exit(status = 3) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.say(&mut body, "host", "bye");
        let (host, status) = (w.field(&body, "said", 0), w.c.b.u64_lit(3));
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        let found = function(&program, "main");
        assert!(found.blocks[0].params.is_empty());
        assert_eq!(found.blocks[0].end, End::Unreachable);
        assert_eq!(ran_whole(&program, "main_exit"), "bye\nexit 3\n");
    });
}

#[test]
fn a_main_of_another_type_is_refused_with_the_type_it_should_have() {
    with_big_stack(|| {
        let region = Region::new();
        // main = function (host: Host(.Nil), status: u64) -> (host: Host(.Nil)) { exit(status) }
        let mut w = World::new();
        let (host_ty, u64_ty) = (w.host_ty, w.c.u64_ty);
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.param(&mut body, Written::None, "status", u64_ty);
        let (host, status) = (w.v(&body, "host"), w.v(&body, "status"));
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        let Err(errors) = w.lowered(entries) else {
            panic!("the lowering gave a program");
        };
        let [LowerError::WrongMain { expected, .. }] = errors.as_slice() else {
            panic!("{errors:?}");
        };
        assert_eq!(*expected, lus_backend::lower::instance::MAIN_TYPE);

        // main = function (x: u64) -> u64 { x }: no `Host` at all.
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let value = w.v(&body, "x");
        let main = w.define("main", body, u64_ty, value);
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        let Err(errors) = w.lowered(entries) else {
            panic!("the lowering gave a program");
        };
        assert!(
            matches!(errors.as_slice(), [LowerError::WrongMain { .. }]),
            "{errors:?}"
        );

        // main = function (host: Host(.Nil)) -> Unit { discard }: the `Host` is not
        // given back.
        let mut w = World::new();
        let (host_ty, unit_ty) = (w.host_ty, w.c.unit_ty);
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let value = w.fact();
        let main = w.define("main", body, unit_ty, value);
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        // The checker would refuse the token left at the `}`; the type alone
        // is what the lowering reads.
        let lowered = {
            let mut levels = w.c.b.level_graph();
            let mut cx = w.c.b.take_cx(&region);
            // `main` runs by its type, which is what the checker gives.
            let info = CheckInfo {
                erased: vec![Kind::Runs; main.index() as usize + 1],
                ..CheckInfo::default()
            };
            let checked = Checked::assumed(cx.signature());
            lower_entries(
                &mut cx,
                &mut levels,
                &checked,
                &info,
                &|_| String::new(),
                &|_| "hand.main".to_string(),
                entries,
                target(),
            )
        };
        let Err(errors) = lowered else {
            panic!("the lowering gave a program");
        };
        assert!(
            matches!(errors.as_slice(), [LowerError::WrongMain { .. }]),
            "{errors:?}"
        );
    });
}

#[test]
fn a_definition_the_checker_gave_no_kind_stops_the_lowering_before_it_starts() {
    with_big_stack(|| {
        let region = Region::new();
        // The same `main`, with a `CheckInfo` that says nothing of it: the
        // lowering cannot tell code from a ghost, so it lowers nothing.
        let mut w = World::new();
        let (host_ty, unit_ty) = (w.host_ty, w.c.unit_ty);
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let value = w.fact();
        let main = w.define("main", body, unit_ty, value);
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        let lowered = {
            let mut levels = w.c.b.level_graph();
            let mut cx = w.c.b.take_cx(&region);
            let checked = Checked::assumed(cx.signature());
            lower_entries(
                &mut cx,
                &mut levels,
                &checked,
                &CheckInfo::default(),
                &|_| String::new(),
                &|_| "hand.main".to_string(),
                entries,
                target(),
            )
        };
        let Err(errors) = lowered else {
            panic!("the lowering gave a program");
        };
        assert!(
            errors.iter().all(|error| matches!(
                error,
                LowerError::Internal {
                    what: "a definition the checker gave no kind",
                    ..
                }
            )) && !errors.is_empty(),
            "{errors:?}"
        );
    });
}

// ---- an array in the frame whose length runs ----------------------------------------------

/// The states of a loop and what it gives, written where `outer` has got
/// to: the types of the states stand under the states before them, and the
/// fields of the result under every state.
fn loop_sig(w: &mut World, outer: &Names, write: &dyn Fn(&mut World, &mut Sig)) -> Sig {
    let mut sig = Sig {
        names: outer.clone(),
        binders: Vec::new(),
    };
    write(w, &mut sig);
    sig
}

impl World {
    /// `Array(u64, natural(count))` and `natural(count)` where `names` has got to,
    /// for a count that runs.
    fn words_of(&mut self, names: &Names, count: &str) -> (TermId, TermId) {
        let count = names.var(&mut self.c, count);
        let len = self.c.b.nat_of(self.nat, count);
        (self.c.b.array(self.c.u64_ty, len), len)
    }

    /// `Access(Array(u64, natural(count)), block.0, .Uninitialized, 1)` where `names`
    /// has got to: the whole access to the block `alloca` gave.
    fn block_access(&mut self, names: &Names, count: &str, block: &str) -> TermId {
        let (array, _) = self.words_of(names, count);
        let block = names.var(&mut self.c, block);
        let (at, empty, one) = (
            self.c.b.proj(block, 0, "_"),
            self.c.uninit_of(array),
            self.c.b.whole(),
        );
        self.c.access_of(array, at, empty, one)
    }

    /// The body of a loop as a block reads: the names of `outer`, then the
    /// states of the loop, then the loop itself, whose type is the function
    /// type of its states.
    fn loop_body(
        &mut self,
        outer: &Body,
        name: &str,
        states: usize,
        write: &dyn Fn(&mut World, &mut Sig),
    ) -> Body {
        let sig = loop_sig(self, &outer.names, write);
        let mut inner = Body {
            lets: Vec::new(),
            params: Vec::new(),
            ..outer.clone()
        };
        for (binder, state) in sig
            .binders
            .iter()
            .zip(&sig.names.0[outer.names.0.len()..])
            .take(states)
        {
            inner.names.push(state);
            inner.types.push(binder.ty);
        }
        // The type of the loop, written again under its own states.
        let again = loop_sig(self, &inner.names, write);
        let own = again.function(&mut self.c, states, PiClass::Computed);
        inner.names.push(name);
        inner.types.push(own);
        inner
    }

    /// `loop name(states = starts) -> result { body }` where `outer` has got
    /// to, bounded: the term of the loop applied to the first value of each
    /// state.
    #[allow(clippy::too_many_arguments)]
    fn loop_of(
        &mut self,
        outer: &Body,
        name: &str,
        states: usize,
        write: &dyn Fn(&mut World, &mut Sig),
        body: TermId,
        starts: &[TermId],
    ) -> TermId {
        let sig = loop_sig(self, &outer.names, write);
        let (taken, given) = sig.binders.split_at(states);
        let result = self.c.b.tuple_ty(given);
        let fix = self.c.b.fix_of_kind(
            name,
            FixKind::Loop,
            taken,
            result,
            body,
            Unfold::Transparent,
        );
        self.c.b.app(fix, starts)
    }

    /// `test = lt(i, count);` where `body` has got to: a `match` looks
    /// at a name.
    fn test_below(&mut self, body: &mut Body, i: &str, count: &str) {
        let (i, count) = (self.v(body, i), self.v(body, count));
        let test = self.less(i, count);
        self.bind(body, "test", test);
    }

    /// `match test { .Yes { yes } .No { no } }` of the type `result`, with
    /// the statements of `body` around it.
    fn below(&mut self, body: &Body, result: TermId, yes: TermId, no: TermId) -> TermId {
        let test = self.v(body, "test");
        let arms = [
            Arm {
                ctor: Some(self.yes),
                names: &[],
                body: yes,
            },
            Arm {
                ctor: Some(self.no),
                names: &[],
                body: no,
            },
        ];
        let dec = self.dec;
        let found = self
            .c
            .b
            .match_full(test, Some(dec), "test", result, &arms, None);
        self.close(body, found)
    }
}

/// `tally = function (count: u64) -> u64`: a block of `count` words in
/// the frame, the cell `i` filled with `i + 1` through the address of the
/// block by one loop, and the cells summed by another.
fn tally(w: &mut World) -> GlobalId {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    w.param(&mut body, Written::None, "count", u64_ty);
    let count = w.v(&body, "count");
    let made = w.c.call(w.alloca, &[u64_ty, count]);
    w.bind(&mut body, "block", made);

    // loop fill(i: u64 = 0, access = block.access) -> (access) {
    //     match lt(i, count) {
    //         .Yes { wrote = write_at(at = block.at, i, value = i + 1); fill(i + 1, wrote.access) }
    //         .No { (access) }
    //     }
    // }
    let fill_sig = |w: &mut World, sig: &mut Sig| {
        let u64_ty = w.c.u64_ty;
        sig.bind(&mut w.c, Written::None, "i", u64_ty);
        let access = w.block_access(&sig.names, "count", "block");
        sig.bind(&mut w.c, Written::None, "access", access);
        let access = w.block_access(&sig.names, "count", "block");
        sig.bind(&mut w.c, Written::None, "access", access);
    };
    let mut inner = w.loop_body(&body, "fill", 2, &fill_sig);
    w.test_below(&mut inner, "i", "count");
    let access_ty = w.block_access(&inner.names, "count", "block");
    let (result, done) = {
        let access = w.v(&inner, "access");
        w.tuple_of(&[("access", access_ty)], &[access])
    };
    let again = {
        let mut turn = w.branch(&inner, &[]);
        let (array, len) = w.words_of(&turn.names, "count");
        let next = {
            let (i, fits) = (w.v(&turn, "i"), w.fact());
            w.next(i, fits)
        };
        let args = [
            u64_ty,
            len,
            w.field(&turn, "block", 0),
            w.c.uninit_of(array),
            w.v(&turn, "i"),
            w.fact(),
            w.fact(),
            w.v(&turn, "access"),
            next,
        ];
        let wrote = w.c.call(w.write_at, &args);
        w.bind(&mut turn, "wrote", wrote);
        let next = {
            let (i, fits) = (w.v(&turn, "i"), w.fact());
            w.next(i, fits)
        };
        let (fill, access) = (w.v(&turn, "fill"), w.field(&turn, "wrote", 0));
        let call = w.c.b.app(fill, &[next, access]);
        w.close(&turn, call)
    };
    let turn = w.below(&inner, result, again, done);
    let (zero, access) = (w.c.b.u64_lit(0), w.field(&body, "block", 1));
    let filled = w.loop_of(&body, "fill", 2, &fill_sig, turn, &[zero, access]);
    w.bind(&mut body, "filled", filled);

    // loop sum(i: u64 = 0, total: u64 = 0, access = filled.access) -> (total, access) {
    //     match lt(i, count) {
    //         .Yes { got = read_at(at = block.at, i); sum(i + 1, fixed_integer_sum(total, got.got), got.access) }
    //         .No { (total, access) }
    //     }
    // }
    let sum_sig = |w: &mut World, sig: &mut Sig| {
        let u64_ty = w.c.u64_ty;
        sig.bind(&mut w.c, Written::None, "i", u64_ty);
        sig.bind(&mut w.c, Written::None, "total", u64_ty);
        let access = w.block_access(&sig.names, "count", "block");
        sig.bind(&mut w.c, Written::None, "access", access);
        sig.bind(&mut w.c, Written::None, "total", u64_ty);
        let access = w.block_access(&sig.names, "count", "block");
        sig.bind(&mut w.c, Written::None, "access", access);
    };
    let mut inner = w.loop_body(&body, "sum", 3, &sum_sig);
    w.test_below(&mut inner, "i", "count");
    let (result, done) = {
        let (total, access) = (w.v(&inner, "total"), w.v(&inner, "access"));
        // The type of the second field stands under the first.
        let mut under = inner.names.clone();
        under.push("total");
        let access_ty = w.block_access(&under, "count", "block");
        w.tuple_of(
            &[("total", u64_ty), ("access", access_ty)],
            &[total, access],
        )
    };
    let again = {
        let mut turn = w.branch(&inner, &[]);
        let (array, len) = w.words_of(&turn.names, "count");
        let args = [
            u64_ty,
            len,
            w.field(&turn, "block", 0),
            w.c.uninit_of(array),
            w.c.b.whole(),
            w.v(&turn, "i"),
            w.fact(),
            w.fact(),
            w.v(&turn, "access"),
        ];
        let got = w.c.call(w.read_at, &args);
        w.bind(&mut turn, "got", got);
        let next = {
            let (i, fits) = (w.v(&turn, "i"), w.fact());
            w.next(i, fits)
        };
        let more = {
            let (total, got, fits) = (w.v(&turn, "total"), w.field(&turn, "got", 0), w.fact());
            w.sum(total, got, fits)
        };
        let (sum, access) = (w.v(&turn, "sum"), w.field(&turn, "got", 1));
        let call = w.c.b.app(sum, &[next, more, access]);
        w.close(&turn, call)
    };
    let turn = w.below(&inner, result, again, done);
    let (zero, none, access) = (
        w.c.b.u64_lit(0),
        w.c.b.u64_lit(0),
        w.field(&body, "filled", 0),
    );
    let summed = w.loop_of(&body, "sum", 3, &sum_sig, turn, &[zero, none, access]);
    w.bind(&mut body, "summed", summed);

    // The cells end with the block: their access is given up.
    let (array, _) = w.words_of(&body.names, "count");
    let args = [
        array,
        w.field(&body, "block", 0),
        w.c.uninit_of(array),
        w.c.b.whole(),
        w.field(&body, "summed", 1),
    ];
    let spare = w.c.call(w.discard, &args);
    w.bind(&mut body, "spare", spare);
    let value = w.field(&body, "summed", 0);
    w.define("tally", body, u64_ty, value)
}

#[test]
fn a_block_in_the_frame_is_filled_through_its_address_in_a_loop_and_summed() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        let tally = tally(&mut w);
        // main = function (host: Host(.Nil)) -> (host: Host(_)) { exit(status = tally(count = 5)) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let five = w.c.b.u64_lit(5);
        let total = w.c.call(tally, &[five]);
        w.bind(&mut body, "total", total);
        let (host, status) = (w.v(&body, "host"), w.v(&body, "total"));
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        let found = function(&program, "tally");
        let ops = ops_of(found);
        // One block of the frame, whose length is the parameter.
        let stack = |op: &Op| matches!(op, Op::Alloca { of, .. } if *of == Lay::Leaf(Ty::I64));
        assert_eq!(count(found, stack), 1, "{ops:?}");
        assert!(
            matches!(found.blocks[0].insts[0].op, Op::Alloca { .. }),
            "{ops:?}"
        );
        // A loop is a block and a jump: one store in the first, one load in
        // the second, each at the address of the block and an index.
        assert_eq!(count(found, is_store), 1, "{ops:?}");
        assert_eq!(count(found, is_load), 1, "{ops:?}");
        assert!(
            ops.iter().all(|op| !matches!(op, Op::Call { .. })),
            "{ops:?}"
        );
        assert_eq!(ran(&program, "tally", &[5]).0, words(&[15]));
        assert_eq!(ran(&program, "tally", &[0]).0, words(&[0]));
        assert_eq!(ran(&program, "tally", &[100]).0, words(&[5050]));
        assert_eq!(ran_whole(&program, "alloca_sum"), "exit 15\n");
    });
}

#[test]
fn the_address_of_a_block_in_the_frame_is_returned_and_not_used() {
    with_big_stack(|| {
        let mut w = World::new();
        let (host_ty, u64_ty) = (w.host_ty, w.c.u64_ty);
        // given = function (count: u64) -> Pointer(Array(u64, natural(count))): the
        // address of a block of its own frame, whose cells ended with it.
        let mut body = Body::default();
        w.param(&mut body, Written::None, "count", u64_ty);
        let count = w.v(&body, "count");
        let made = w.c.call(w.alloca, &[u64_ty, count]);
        w.bind(&mut body, "block", made);
        let (array, _) = w.words_of(&body.names, "count");
        let args = [
            array,
            w.field(&body, "block", 0),
            w.c.uninit_of(array),
            w.c.b.whole(),
            w.field(&body, "block", 1),
        ];
        let spare = w.c.call(w.discard, &args);
        w.bind(&mut body, "spare", spare);
        let value = w.field(&body, "block", 0);
        // The type of the result stands under the parameter alone.
        let result = {
            let mut under = Names::default();
            under.push("count");
            let (array, _) = w.words_of(&under, "count");
            w.c.ref_of(array)
        };
        let given = w.define("given", body, result, value);

        // main = function (host: Host(.Nil)) -> (host: Host(_)) { kept = given(count = 4); exit(status = 9) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let four = w.c.b.u64_lit(4);
        let kept = w.c.call(given, &[four]);
        w.bind(&mut body, "kept", kept);
        let (host, status) = (w.v(&body, "host"), w.c.b.u64_lit(9));
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        let found = function(&program, "given");
        assert_eq!(found.results, vec![Ty::Ptr]);
        // What it returns is the address the `alloca` gave.
        let [inst] = found.blocks[0].insts.as_slice() else {
            panic!("{:?}", ops_of(found));
        };
        assert!(matches!(inst.op, Op::Alloca { .. }), "{:?}", inst.op);
        assert_eq!(found.blocks[0].end, End::Return(inst.results.clone()));
        assert!(matches!(
            ran(&program, "given", &[4]).0.as_slice(),
            [RunValue::Ptr(_)]
        ));
        assert_eq!(ran_whole(&program, "alloca_returned"), "exit 9\n");
    });
}

// ---- the `pub` definitions of the root module are C symbols ----------------------------

/// `twice = function (x: u64) -> u64 { fixed_integer_sum(x, x) }`.
fn twice(w: &mut World) -> GlobalId {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    w.param(&mut body, Written::None, "x", u64_ty);
    let (x, again, fits) = (w.v(&body, "x"), w.v(&body, "x"), w.fact());
    let value = w.sum(x, again, fits);
    w.define("twice", body, u64_ty, value)
}

/// What a program with no `main` prints and ends with when `clang` builds
/// it with a C file that holds `main`, at `-O0` and at `-O2`.
fn built_with_c(program: &Program, name: &str, c_source: &str) -> String {
    let clang = match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    };
    let ir = match emit(program, target(), EmitOptions { facts: true }) {
        Ok(ir) => ir,
        Err(error) => panic!("`{name}` has no LLVM IR: {error:?}"),
    };
    let mut found: Option<String> = None;
    for opt in [OptLevel::O0, OptLevel::O2] {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join("body_tokens")
            .join(name)
            .join(opt.name());
        // A stale file of an earlier run would be read as this run's.
        let _ = std::fs::remove_dir_all(&dir);
        if let Err(error) = std::fs::create_dir_all(&dir) {
            panic!("cannot make {}: {error}", dir.display());
        }
        let caller = dir.join("caller.c");
        if let Err(error) = std::fs::write(&caller, c_source) {
            panic!("cannot write {}: {error}", caller.display());
        }
        let out = dir.join(name);
        let job = BuildJob {
            ir: &ir,
            link: &[Link::Input(caller)],
            out: out.clone(),
            target: target(),
            opt,
            object_only: false,
        };
        if let Err(error) = clang.build(&job) {
            panic!("`{name}` at {}: {error}", opt.name());
        }
        let result = match run_built(&out, Duration::from_secs(20)) {
            Ok(result) => result,
            Err(error) => panic!("`{name}` at {}: {error}", opt.name()),
        };
        let text = transcript(&result.stdout, result.status);
        match &found {
            Some(first) => assert_eq!(&text, first, "`{name}` at {}", opt.name()),
            None => found = Some(text),
        }
    }
    found.unwrap_or_default()
}

/// The line of a module of LLVM that starts so.
fn llvm_line(program: &Program, start: &str) -> String {
    let module = match emit(program, target(), EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    module
        .lines()
        .find(|line| line.starts_with(start))
        .unwrap_or_else(|| panic!("no line starts with `{start}` in:\n{module}"))
        .to_string()
}

#[test]
fn a_pub_definition_of_the_root_module_is_a_c_symbol_and_a_re_export_an_alias() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let twice = twice(&mut w);
        // again = twice: a definition whose value is another global.
        let x = w.c.b.written(Written::None, "x", u64_ty);
        let (ty, value) = (w.c.b.pi(&[x], u64_ty), w.c.b.global(twice));
        let again = w.constant("again", ty, value);
        // flip = function (p: Point) -> Point { .Point(p.y, p.x) }
        let point_ty = w.ty(w.point);
        let mut body = Body::default();
        w.param(&mut body, Written::None, "p", point_ty);
        let (y, x) = (w.field(&body, "p", 1), w.field(&body, "p", 0));
        let value = w.point_at(y, x);
        let flip = w.define("flip", body, point_ty, value);
        // same = function (T: free Type, x: T) -> T { x }: one function for
        // each `T`, so no one C type.
        let mut body = Body::default();
        let many = w.c.b.sort_of(SortClass::Many);
        w.param(&mut body, Written::None, "T", many);
        let held = w.v(&body, "T");
        w.param(&mut body, Written::None, "x", held);
        let (result, value) = (w.v(&body, "T"), w.v(&body, "x"));
        let same = w.define("same", body, result, value);
        // apply = function (step: function (x: u64) -> u64, seed: u64) ->
        // u64 { step(seed) }: a code address does not cross to C.
        let mut body = Body::default();
        let x = w.c.b.written(Written::None, "x", u64_ty);
        let step_ty = w.c.b.pi(&[x], u64_ty);
        w.param(&mut body, Written::None, "step", step_ty);
        w.param(&mut body, Written::None, "seed", u64_ty);
        let (step, seed) = (w.v(&body, "step"), w.v(&body, "seed"));
        let value = w.c.b.app(step, &[seed]);
        let apply = w.define("apply", body, u64_ty, value);

        let exports = [
            Exported {
                global: twice,
                name: "twice",
            },
            Exported {
                global: again,
                name: "again",
            },
            Exported {
                global: flip,
                name: "flip",
            },
            Exported {
                global: same,
                name: "same",
            },
            Exported {
                global: apply,
                name: "apply",
            },
        ];
        let entries = Entries {
            exports: &exports,
            ..Entries::default()
        };
        let (program, _) = match w.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };

        // The three that have a C type are symbols, and nothing is lowered
        // of the two that have none.
        let names: Vec<&str> = program.exports.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, vec!["twice", "again", "flip"]);
        let functions: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(functions, vec!["hand_dtwice", "hand_dflip"]);
        assert_eq!(program.exports[0].func, function_id(&program, "twice"));
        assert_eq!(program.exports[1].func, function_id(&program, "twice"));
        assert_eq!(program.exports[2].func, function_id(&program, "flip"));
        let text = print_program(&program);
        assert!(
            text.contains("export twice(i64) -> i64 = hand_dtwice\n"),
            "{text}"
        );
        assert!(
            text.contains("export again(i64) -> i64 = hand_dtwice\n"),
            "{text}"
        );
        assert!(
            text.contains("export flip(Point) -> Point = hand_dflip\n"),
            "{text}"
        );

        // In the LLVM a symbol is a function of C's convention under its own
        // name, and the re-export an alias of the symbol it names.
        assert_eq!(
            llvm_line(&program, "define i64 @twice("),
            "define i64 @twice(i64 %a0) nounwind {"
        );
        assert_eq!(
            llvm_line(&program, "@again = "),
            "@again = alias i64 (i64), ptr @twice"
        );
        assert!(
            llvm_line(
                &program,
                "define internal fastcc noundef i64 @f.hand_dtwice("
            )
            .ends_with('{')
        );

        assert_eq!(ran(&program, "twice", &[21]).0, words(&[42]));
        assert_eq!(ran(&program, "flip", &[1, 2]).0, words(&[2, 1]));
        let caller = "\
#include <stdint.h>
#include <stdio.h>

struct point {
    uint64_t x;
    uint64_t y;
};

uint64_t twice(uint64_t x);
uint64_t again(uint64_t x);
struct point flip(struct point p);

int main(void) {
    struct point p = flip((struct point){1, 2});
    printf(\"%llu %llu %llu %llu\\n\", (unsigned long long)twice(21),
           (unsigned long long)again(4), (unsigned long long)p.x,
           (unsigned long long)p.y);
    return 0;
}
";
        assert_eq!(
            built_with_c(&program, "exports", caller),
            "42 8 2 1\nexit 0\n"
        );
    });
}

#[test]
fn main_is_the_c_main_and_no_other_symbol() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        let twice = twice(&mut w);
        // main = function (host: Host(.Nil)) -> (host: Host(_)) { puts(text = "hello"); }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.say(&mut body, "host", "hello");
        let host = w.field(&body, "said", 0);
        let (result, value) = w.host_back(host);
        let main = w.define("main", body, result, value);
        let exports = [
            Exported {
                global: main,
                name: "main",
            },
            Exported {
                global: twice,
                name: "twice",
            },
        ];
        let entries = Entries {
            main: Some(main),
            exports: &exports,
            ..Entries::default()
        };
        let (program, _) = match w.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        // `twice` is in the program for being a symbol: `main` does not
        // call it.
        let names: Vec<&str> = program.exports.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, vec!["twice"]);
        assert_eq!(ran_whole(&program, "main_and_exports"), "hello\nexit 0\n");
    });
}

#[test]
fn a_pub_definition_named_as_a_symbol_of_other_c_types_is_refused() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        let twice = twice(&mut w);
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        w.say(&mut body, "host", "hello");
        let host = w.field(&body, "said", 0);
        let (result, value) = w.host_back(host);
        let main = w.define("main", body, result, value);
        // The program calls the `puts` of C, which takes an address.
        let exports = [Exported {
            global: twice,
            name: "puts",
        }];
        let entries = Entries {
            main: Some(main),
            exports: &exports,
            ..Entries::default()
        };
        let Err(errors) = w.lowered(entries) else {
            panic!("the lowering gave a program");
        };
        assert!(
            matches!(errors.as_slice(), [LowerError::SymbolHasTwoTypes { .. }]),
            "{errors:?}"
        );
    });
}

// ---- a parameter the result names is given back in place -------------------------------

/// `name = type { name(a: u64, b: u64, c: u64, d: u64) }`, of the class
/// written when one is: a record of four words.
fn four_fields(w: &mut World, name: &str, class: Option<Class>) -> (TermId, CtorId) {
    let u64_ty = w.c.u64_ty;
    let id = w.c.b.declare_type_of(name, &[], &[], class);
    let fields: Vec<Binder> = ["a", "b", "c", "d"]
        .iter()
        .map(|field| w.c.b.written(Written::None, field, u64_ty))
        .collect();
    let of = w.c.b.declare_ctor(id, name, &fields, &[]);
    (w.c.b.type_con(id), of)
}

/// A record of four words made of these.
fn four_of(w: &mut World, of: CtorId, fields: [TermId; 4]) -> TermId {
    let head = w.c.b.ctor(of);
    w.c.b.app(head, &fields)
}

/// `name = function (buffer: ty, x: u64) -> (buffer, n: u64) { (buffer, n =
/// fixed_integer_sum(buffer.b, x)) }`: the buffer is given back as it was taken.
fn count_in(w: &mut World, name: &str, ty: TermId) -> GlobalId {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    w.param(&mut body, Written::None, "buffer", ty);
    w.param(&mut body, Written::None, "x", u64_ty);
    let (b, x, fits) = (w.field(&body, "buffer", 1), w.v(&body, "x"), w.fact());
    let n = w.sum(b, x, fits);
    let buffer = w.v(&body, "buffer");
    let (result, value) = w.tuple_of(&[("buffer", ty), ("n", u64_ty)], &[buffer, n]);
    w.define(name, body, result, value)
}

/// `set = function (buffer: ty, x: u64) -> (buffer, old: u64) { (buffer =
/// .Big(buffer.a, x, buffer.c, buffer.d), old = buffer.b) }`: one field of
/// the buffer changes.
fn set_in(w: &mut World, ty: TermId, of: CtorId) -> GlobalId {
    let u64_ty = w.c.u64_ty;
    let mut body = Body::default();
    w.param(&mut body, Written::None, "buffer", ty);
    w.param(&mut body, Written::None, "x", u64_ty);
    let fields = [
        w.field(&body, "buffer", 0),
        w.v(&body, "x"),
        w.field(&body, "buffer", 2),
        w.field(&body, "buffer", 3),
    ];
    let (buffer, old) = (four_of(w, of, fields), w.field(&body, "buffer", 1));
    let (result, value) = w.tuple_of(&[("buffer", ty), ("old", u64_ty)], &[buffer, old]);
    w.define("set", body, result, value)
}

/// The text of one function of a program.
fn text_of(program: &Program, name: &str) -> String {
    let text = print_program(program);
    let head = format!("function hand_d{name}(");
    let lines: Vec<&str> = text
        .lines()
        .skip_while(|line| !line.starts_with(&head))
        .take_while(|line| *line != "}")
        .collect();
    assert!(!lines.is_empty(), "no function {name} in:\n{text}");
    lines.join("\n")
}

#[test]
fn a_binder_the_result_names_is_the_address_of_its_cell_and_is_not_returned() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let (big, big_of) = four_fields(&mut w, "Big", None);
        let counted = count_in(&mut w, "count", big);
        // caller = function (x: u64) -> u64 { r = count(.Big(1, x, 3, 4),
        // 5); fixed_integer_sum(r.n, r.buffer.d) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let fields = [
            w.c.b.u64_lit(1),
            w.v(&body, "x"),
            w.c.b.u64_lit(3),
            w.c.b.u64_lit(4),
        ];
        let (made, five) = (four_of(&mut w, big_of, fields), w.c.b.u64_lit(5));
        let call = w.c.call(counted, &[made, five]);
        w.bind(&mut body, "r", call);
        let (n, buffer, fits) = (w.field(&body, "r", 1), w.field(&body, "r", 0), w.fact());
        let d = w.c.b.proj(buffer, 3, "_");
        let value = w.sum(n, d, fits);
        let caller = w.define("caller", body, u64_ty, value);

        let program = w.lower(&[caller]);
        // The buffer goes in as one address and does not come back: what
        // the function gives back in registers is `n` alone.
        let found = function(&program, "count");
        let params: Vec<Ty> = found.blocks[0].params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(params, vec![Ty::Ptr, Ty::I64]);
        assert_eq!(found.results, vec![Ty::I64]);
        // Nothing of the buffer is copied: the one field the body reads is
        // one load, and giving the buffer back writes nothing.
        assert_eq!(
            text_of(&program, "count"),
            "\
function hand_dcount(v0: ptr nonnull deref 32, v1: i64) -> (i64) {
b0(v0: ptr, v1: i64):
    v2 = fieldaddr v0, Big, 1
    v3 = load v2 : i64
    v4 = int addnuw i64 v3, v1
    return v4"
        );
        // The caller holds the buffer in a slot of its frame for the call,
        // and reads what came back from it.
        let found = function(&program, "caller");
        assert_eq!(count(found, is_slot), 1);
        assert_eq!(count(found, is_store), 4);
        assert_eq!(ran(&program, "caller", &[10]).0, words(&[19]));
    });
}

#[test]
fn what_a_function_gives_back_in_place_is_stored_where_it_changed() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let (big, big_of) = four_fields(&mut w, "Big", None);
        let set = set_in(&mut w, big, big_of);
        // caller = function (x: u64) -> u64 { r = set(.Big(1, 2, 3, 4), x);
        // fixed_integer_sum(r.old, r.buffer.b) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let fields = [1, 2, 3, 4].map(|number| w.c.b.u64_lit(number));
        let (made, x) = (four_of(&mut w, big_of, fields), w.v(&body, "x"));
        let call = w.c.call(set, &[made, x]);
        w.bind(&mut body, "r", call);
        let (old, buffer, fits) = (w.field(&body, "r", 1), w.field(&body, "r", 0), w.fact());
        let b = w.c.b.proj(buffer, 1, "_");
        let value = w.sum(old, b, fits);
        let caller = w.define("caller", body, u64_ty, value);

        let program = w.lower(&[caller]);
        let found = function(&program, "set");
        assert_eq!(found.results, vec![Ty::I64]);
        // The three fields that stay are read from their places and are
        // there still, so the one that changes is the one store.
        assert_eq!(count(found, is_store), 1, "{}", text_of(&program, "set"));
        let text = text_of(&program, "set");
        assert!(text.contains("fieldaddr v0, Big, 1"), "{text}");
        assert!(text.contains("store v"), "{text}");
        assert_eq!(ran(&program, "caller", &[40]).0, words(&[42]));
    });
}

#[test]
fn a_binder_of_two_words_the_result_names_stays_in_registers() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let point_ty = w.ty(w.point);
        // turn = function (p: Point, x: u64) -> (p, n: u64) { (p, n =
        // fixed_integer_sum(p.x, x)) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "p", point_ty);
        w.param(&mut body, Written::None, "x", u64_ty);
        let (px, x, fits) = (w.field(&body, "p", 0), w.v(&body, "x"), w.fact());
        let n = w.sum(px, x, fits);
        let p = w.v(&body, "p");
        let (result, value) = w.tuple_of(&[("p", point_ty), ("n", u64_ty)], &[p, n]);
        let turn = w.define("turn", body, result, value);

        let program = w.lower(&[turn]);
        let found = function(&program, "turn");
        let params: Vec<Ty> = found.blocks[0].params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(params, vec![Ty::I64, Ty::I64, Ty::I64]);
        assert_eq!(found.results, vec![Ty::I64, Ty::I64, Ty::I64]);
        assert_eq!(count(found, is_load) + count(found, is_store), 0);
        assert_eq!(ran(&program, "turn", &[1, 2, 5]).0, words(&[1, 2, 6]));
    });
}

#[test]
fn a_binder_given_up_to_a_call_is_handed_on_in_its_cell() {
    with_big_stack(|| {
        // Of class `linear` the buffer is given up by the call, so its cell goes
        // with it and nothing is copied. Of class `free` it may be read again,
        // and the call takes a copy.
        for (class, copies) in [(Some(Class::One), false), (None, true)] {
            let mut w = World::new();
            let u64_ty = w.c.u64_ty;
            let (big, big_of) = four_fields(&mut w, "Big", class);
            // inner = function (buffer: Big, x: u64) -> (buffer, n: u64) {
            // (buffer, n = x) }
            let mut body = Body::default();
            w.param(&mut body, Written::None, "buffer", big);
            w.param(&mut body, Written::None, "x", u64_ty);
            let (buffer, x) = (w.v(&body, "buffer"), w.v(&body, "x"));
            let fields = [("buffer", big), ("n", u64_ty)];
            let (result, value) = w.tuple_of(&fields, &[buffer, x]);
            let inner = w.define("inner", body, result, value);
            // outer = function (buffer: Big, x: u64) -> (buffer, n: u64) {
            // inner(buffer, x) }
            let mut body = Body::default();
            w.param(&mut body, Written::None, "buffer", big);
            w.param(&mut body, Written::None, "x", u64_ty);
            let (buffer, x) = (w.v(&body, "buffer"), w.v(&body, "x"));
            let value = w.c.call(inner, &[buffer, x]);
            let outer = w.define("outer", body, result, value);
            // caller = function (x: u64) -> (buffer: Big, n: u64) {
            // outer(.Big(x, 2, 3, 4), 7) }: it takes no buffer, so what it
            // gives back is in registers.
            let mut body = Body::default();
            w.param(&mut body, Written::None, "x", u64_ty);
            let fields = [
                w.v(&body, "x"),
                w.c.b.u64_lit(2),
                w.c.b.u64_lit(3),
                w.c.b.u64_lit(4),
            ];
            let (made, seven) = (four_of(&mut w, big_of, fields), w.c.b.u64_lit(7));
            let value = w.c.call(outer, &[made, seven]);
            let caller = w.define("caller", body, result, value);

            let program = w.lower(&[caller]);
            let found = function(&program, "outer");
            let text = text_of(&program, "outer");
            if copies {
                assert_eq!(count(found, is_slot), 1, "{text}");
                assert_eq!(count(found, is_load), 8, "{text}");
                assert_eq!(count(found, is_store), 8, "{text}");
            } else {
                assert_eq!(
                    text,
                    "\
function hand_douter(v0: ptr nonnull deref 32, v1: i64) -> (i64) {
b0(v0: ptr, v1: i64):
    v2 = call hand_dinner(v0, v1)
    return v2"
                );
            }
            assert_eq!(function(&program, "caller").results, vec![Ty::I64; 5]);
            assert_eq!(ran(&program, "caller", &[1]).0, words(&[1, 2, 3, 4, 7]));
        }
    });
}

#[test]
fn a_function_that_gives_a_binder_back_in_place_is_called_from_c_through_its_leaves() {
    with_big_stack(|| {
        let mut w = World::new();
        let (big, big_of) = four_fields(&mut w, "Big", None);
        let set = set_in(&mut w, big, big_of);
        let exports = [Exported {
            global: set,
            name: "set",
        }];
        let entries = Entries {
            exports: &exports,
            ..Entries::default()
        };
        let (program, _) = match w.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        // What C calls, and what a code address names, takes the leaves of
        // the buffer and gives the leaves of the result back: it puts the
        // buffer in a slot for the call.
        let entry = function(&program, "set_dcode");
        assert_eq!(program.exports[0].func, function_id(&program, "set_dcode"));
        let params: Vec<Ty> = entry.blocks[0].params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(params, vec![Ty::I64; 5]);
        assert_eq!(entry.results, vec![Ty::I64; 5]);
        assert_eq!(count(entry, is_slot), 1);
        assert_eq!(
            ran(&program, "set_dcode", &[1, 2, 3, 4, 9]).0,
            words(&[1, 9, 3, 4, 2])
        );
        let caller = "\
#include <stdint.h>
#include <stdio.h>

struct big {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
};

struct back {
    struct big buffer;
    uint64_t old;
};

struct back set(struct big buffer, uint64_t x);

int main(void) {
    struct back r = set((struct big){1, 2, 3, 4}, 9);
    printf(\"%llu %llu %llu %llu %llu\\n\", (unsigned long long)r.buffer.a,
           (unsigned long long)r.buffer.b, (unsigned long long)r.buffer.c,
           (unsigned long long)r.buffer.d, (unsigned long long)r.old);
    return 0;
}
";
        assert_eq!(
            built_with_c(&program, "in_place_from_c", caller),
            "1 9 3 4 2\nexit 0\n"
        );
    });
}

#[test]
fn a_program_that_gives_buffers_back_in_place_runs_the_same_built_and_interpreted() {
    with_big_stack(|| {
        let mut w = World::new();
        let host_ty = w.host_ty;
        let (big, big_of) = four_fields(&mut w, "Big", None);
        let count = count_in(&mut w, "count", big);
        let set = set_in(&mut w, big, big_of);
        // main = function (host: Host(.Nil)) -> (host: Host(_)) {
        //     r = count(.Big(1, 2, 3, 4), 5);   -- n = 7
        //     s = set(r.buffer, 9);             -- old = 2, b = 9
        //     t = count(s.buffer, s.old);       -- n = 11
        //     exit(host, fixed_integer_sum(r.n, t.n))     -- 18
        // }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "host", host_ty);
        let fields = [1, 2, 3, 4].map(|number| w.c.b.u64_lit(number));
        let (made, five) = (four_of(&mut w, big_of, fields), w.c.b.u64_lit(5));
        let call = w.c.call(count, &[made, five]);
        w.bind(&mut body, "r", call);
        let (buffer, nine) = (w.field(&body, "r", 0), w.c.b.u64_lit(9));
        let call = w.c.call(set, &[buffer, nine]);
        w.bind(&mut body, "s", call);
        let (buffer, old) = (w.field(&body, "s", 0), w.field(&body, "s", 1));
        let call = w.c.call(count, &[buffer, old]);
        w.bind(&mut body, "t", call);
        let (first, second, fits) = (w.field(&body, "r", 1), w.field(&body, "t", 1), w.fact());
        let status = w.sum(first, second, fits);
        let host = w.v(&body, "host");
        let value = w.c.call(w.exit, &[host, status]);
        let (result, _) = w.host_back(host);
        let main = w.define("main", body, result, value);

        let program = w.lower_main(main);
        assert_eq!(function(&program, "count").results, vec![Ty::I64]);
        assert_eq!(function(&program, "set").results, vec![Ty::I64]);
        assert_eq!(ran_whole(&program, "in_place"), "exit 18\n");
    });
}

#[test]
fn a_tail_call_hands_on_the_cell_of_the_binder_it_gives_back() {
    with_big_stack(|| {
        let mut w = World::new();
        let u64_ty = w.c.u64_ty;
        let (big, big_of) = four_fields(&mut w, "Big", None);
        // walk = function (buffer: Big, i: u64, limit: u64) -> (buffer, n: u64) {
        //     test = lt(i, limit);
        //     match test {
        //         .Yes { walk(.Big(buffer.a, i, buffer.c, buffer.d), i + 1, limit) }
        //         .No { (buffer, n = buffer.b) }
        //     }
        // }
        let mut params = Body::default();
        w.param(&mut params, Written::None, "buffer", big);
        w.param(&mut params, Written::None, "i", u64_ty);
        w.param(&mut params, Written::None, "limit", u64_ty);
        let given = [
            w.c.b.written(Written::None, "buffer", big),
            w.c.b.written(Written::None, "n", u64_ty),
        ];
        let result = w.c.b.tuple_ty(&given);
        let ty = w.c.b.pi(&params.params, result);
        let walk = w.declare("walk", ty);

        let mut body = params.clone();
        w.test_below(&mut body, "i", "limit");
        let fields = [
            w.field(&body, "buffer", 0),
            w.v(&body, "i"),
            w.field(&body, "buffer", 2),
            w.field(&body, "buffer", 3),
        ];
        let (i, fits, limit) = (w.v(&body, "i"), w.fact(), w.v(&body, "limit"));
        let (next, more) = (four_of(&mut w, big_of, fields), w.next(i, fits));
        let yes = w.c.call(walk, &[next, more, limit]);
        let (buffer, n) = (w.v(&body, "buffer"), w.field(&body, "buffer", 1));
        let no = w.c.b.tuple(result, &[buffer, n]);
        let value = w.below(&body, result, yes, no);
        let lam = w.c.b.lam(&params.params, value);
        w.c.b
            .signature
            .set_global_body(walk, lam)
            .expect("a body set once");

        // caller = function (x: u64) -> (buffer: Big, n: u64) {
        // walk(.Big(x, 9, 3, 4), 0, 3) }
        let mut body = Body::default();
        w.param(&mut body, Written::None, "x", u64_ty);
        let fields = [
            w.v(&body, "x"),
            w.c.b.u64_lit(9),
            w.c.b.u64_lit(3),
            w.c.b.u64_lit(4),
        ];
        let (made, zero, three) = (
            four_of(&mut w, big_of, fields),
            w.c.b.u64_lit(0),
            w.c.b.u64_lit(3),
        );
        let value = w.c.call(walk, &[made, zero, three]);
        let caller = w.define("caller", body, result, value);

        let exports = [Exported {
            global: caller,
            name: "walk_from",
        }];
        let entries = Entries {
            exports: &exports,
            ..Entries::default()
        };
        let (program, _) = match w.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        let found = function(&program, "walk");
        let text = text_of(&program, "walk");
        assert!(found.cycle.is_some(), "{text}");
        assert_eq!(found.results, vec![Ty::I64]);
        // The call is a jump that takes the address this function was
        // handed: the new buffer is written there, where it changed.
        let own = function_id(&program, "walk");
        let cell = found.blocks[0].params[0].0;
        assert!(
            found.blocks.iter().any(|block| matches!(
                &block.end,
                End::TailCall { func, args } if *func == own && args.first() == Some(&cell)
            )),
            "{text}"
        );
        assert_eq!(count(found, is_slot), 0, "{text}");
        assert_eq!(count(found, is_store), 1, "{text}");
        assert_eq!(
            ran(&program, "caller", &[7]).0,
            words(&[7, 2, 3, 4, 2]),
            "{text}"
        );
        // The program `clang` builds gives what the interpreter gave.
        let from_c = "\
#include <stdint.h>
#include <stdio.h>

struct back {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
    uint64_t n;
};

struct back walk_from(uint64_t x);

int main(void) {
    struct back r = walk_from(7);
    printf(\"%llu %llu %llu %llu %llu\\n\", (unsigned long long)r.a,
           (unsigned long long)r.b, (unsigned long long)r.c,
           (unsigned long long)r.d, (unsigned long long)r.n);
    return 0;
}
";
        assert_eq!(
            built_with_c(&program, "in_place_tail_call", from_c),
            "7 2 3 4 2\nexit 0\n"
        );
    });
}
