# Modules: a file is a value, a root is a name, and no `import`

Depends on `tuples.md` (a tuple value and a tuple pattern), `labels.md`
(every field of a module is named, and the pattern by name in N3),
`calls.md` (a default, and `name = e`) and `traits.md` (an instance is a
definition of a module). The examples use the
spelling of `lends.md` and `match.md`.

## Decision

- Every root the compiler is given has a name, `--root std=std`. The name
  is in scope in every file. A path from it descends folders and ends in a
  file: `std.vec`, `std.collections.vec`. The file is the module.
- A module is a value: its `pub` names are its fields. `std.vec.push`
  reaches one, and `vec = std.vec;` binds the module, as any definition
  binds any value. A module has no written type, so it is never a
  parameter or a field. A root or a folder is the head of a path and is
  not a value.
- A pattern on a module is the tuple pattern of `labels.md` N5 on a value
  whose fields are all named, in any order: `(Ptr, Heap, read, write) =
  std.memory;`. A bare name binds the field of that name, `read = rd`
  renames, `pub` before a name exports it, and what is not listed is not
  bound.
- The statement `import` goes, with its three forms and the reserved
  word. A re-export is a definition, `pub Vec = std.vec.Vec;`, or a `pub`
  in the pattern.
- The checker sees every module; a file names only what it reaches from a
  root or from a binding. A `pub` signature mentions `pub` names only. A
  definition of the file hides a name of the prelude.

## Why

The `import` of 2.9 had three forms and was about to get two more, `as`
for a clash between two folders that hold a `vec.lus`, and `pub import`
for a re-export, each a rule of its own (M8), and the roots were searched
in order, first hit wins, which is the `-I` of C and the problem OCaml
5.2 added `-H` to fix. Meanwhile `pub Box = bx.Box;` already passed the
checker: re-export by definition existed, and the rule that forbade it
was not enforced and could not be without one more rule.

A module as a value is Zig, where a file is a struct and `@import` returns
it, and `std.zig` is a list of `pub const mem = @import("mem.zig");`. Zig
removed `usingnamespace` in 0.15 for three reasons that are ours: a reader
finds where a name is defined, the names of a namespace are known from
syntax alone, and "namespaces are good". Go, Oberon and Ada have the same
re-export, a plain alias declaration (`type X = pkg.X`, `TYPE T* = M.T`,
a renaming in the visible part), and Rust's `pub use` is the one that
went wrong, because it sits on a tree of private modules and makes "is this
public?" a question about every `pub use` on the way (RFC 1422, RFC 2126,
`unreachable_pub`). Our files are flat, so the alias says on its own line
where the name comes from.

Named roots come from everywhere else: Rust `crate::` and crate names, Go
import paths, Lean `Mathlib.Foo`. A path that starts with a root says which
library it means, and two roots with a `vec.lus` are `std.vec` and
`app.vec`, so `as` has nothing left to do.

The pattern by name came last, and it is not a rule of the module. A
`pub` added in the middle of a file must break no client, which is the
hazard Cargo documents for glob imports, so no field of a module is
positional: every field is named, in any order, because a module has no
layout (`labels.md` N5). The old list form, `import memory (Ptr, Heap)`,
is that pattern.

What was tried and dropped on the way:

- Keeping `import` as a statement with `as` and `pub import`: two more
  forms for what a definition and a pattern do.
- `import` as an expression, `vec = import std.vec;`: one keyword for the
  root name to carry.
- `self.helper` for a sibling file: a second way to reach the same file,
  and a word. A file names its sibling through the root, `std.memory`
  inside `std/vec.lus`, as Rust's `crate::` and Go's paths do, and renaming
  the library edits its files.
- A root as a value, `s = std;`: its type is the whole library, and the
  graph stops being readable before checking.
- A module that a local may not shadow: a local hides a top-level
  definition everywhere else, and `vec = std.vec;` is one. A parameter named
  `vec` hides it, and the error is the ordinary "no field `push` on `u64`".
- Fields by name for constructors and tuples too, and an external name
  per parameter: dropped here, and decided in `labels.md`.
- A pun only on modules: the same spelling, `(a, b)`, would mean position
  on a tuple and name on a module, told apart by what is on the right.
  `labels.md` makes it one spelling: a field is named by its binder, on a
  tuple as on a module.
- A visibility level between private and `pub` (`pub(crate)`, Ada's child
  packages, Go's `internal/`): each hangs on a layer above the file, which
  we do not have. When packages come, the folder is the unit.

## Rules

### M1. Roots and paths

```
lus check --root std=std --root app=src src/main.lus
```

A root is a directory with a name. The root names and the prelude's names
are a scope outside every file, as the prelude is today; a definition or
a local of the file hides one (M7), so `std = 5;` makes `std.vec` a field
path on a `u64` in that file and touches no other. A path from a root is
`root.folder.file`; each name but the last is a folder, the last is a
file `name.lus`. A path that ends in a folder, or names a file that is
not there, is an error at the path: "`std` has no `vec`", with the
directory that was looked in. A file is under one root, the one whose
directory contains it, and that is the root that names it; when several
roots contain it, the deepest directory names it, and two roots with one
name, or one directory under two names, are errors at the command line.
A file under no root is checked but cannot be reached. A root is a
directory and never a file, so a facade `std/std.lus` is reached as
`std.std`.

`std.prelude` and `std.machine` are the prelude and the machine module;
their `pub` names are in scope bare in every file, below the file's own
(M7). The checker knows `Nat`, `Eq` and `Acc` by name, as today.

### M2. A module is a value

A path that ends in a file is a value. Its fields are the `pub` names of
the file; `std.vec.push` and `vec.push` after `vec = std.vec;` are field
paths (2.10). A module has no type that can be written, so it stands only
where no type is asked: the right side of a definition, the head of a
path, the right side of a pattern binding. Where a type is asked, "a
module has no type: bind it, or reach a field". In the theory a module is
the telescope of its `pub` names in dependency order, a field that is a
type is `0`, a function is `*`, no field is `1`; a field path on a
definition reduces to the field, so `vec.push` is `push` of `vec.lus` and
the backend sees no module.

A definition that binds a module, `vec = std.vec;`, is a definition. Two
in a file with one name is LUS1007; a local named `vec` hides it, as any
local hides any top-level name; `pub vec = std.vec;` exports it, and a
client reaches `app.lib.vec.push`. A binding in a block may bind a module
or take names from one, as a definition does, and the graph counts it as
an edge like any other (M4).

A `pub` definition whose value is a field of another module is a
re-export: `pub Vec = std.vec.Vec;`. It is a definition and nothing else.
The type stays the type of `vec.lus`: its constructors are found through
the alias by the expected type, and its opacity is that of `vec.lus`.
Errors print the type as `vec.Vec`. The backend emits an alias of the
symbol, no call.

### M3. The pattern

```
(Ptr, Heap, read, write) = std.memory;
(read = rd, write = wr) = std.memory;
(pub Vec, pub new, grow = grow) = std.vec;      // error at `grow = grow`: write `grow`
```

It is the pattern of `labels.md` N5 on a value whose fields are all
named: every bare name is a field, `name = new` binds the field `name`
as `new` (the label on the left, as in every list), `name = name`
written out is an error that says to write `name`, the names go in any
order, because a module has no layout, and a field not listed is not
bound. Every field is `*` or `0`, so not binding
one drops nothing. A name that is not a `pub` field is "`memory` has no
`Hepa`", with the closest, and a name that is not `pub` is LUS1005.

`pub` before a name in the pattern exports what it binds: `(pub read =
rd)` exports `rd`, the name the file binds, and the field's name is not a
name of this file. It is allowed at the top level, where `pub` is
allowed, and only there. A pattern on a module is allowed at the top
level and wherever a pattern binding is; a pattern on a module is the one
pattern binding the top level takes, since its fields are `*` or `0` and
a top-level name stays unrestricted (2.2). One name is a definition, `max
= std.ord.max;`: a list of one entry is not a pattern (`punctuation.md`
P3).

### M4. The graph

The graph of modules comes from name resolution, which needs no types: a
path whose head resolves to a root is an edge from the file to the file
the path ends in. A module is loaded when it is first reached. A module
reached while it is still loading is a cycle, LUS1003, with the modules
along it; a file that names itself through the root is a cycle of one. A
local or a definition named like a root hides it, and the path is a field
path, not an edge. There is no rule on where in the file a module is
reached; the library binds its modules at the top.

### M5. Seeing and naming

The checker sees every module in the graph. A value whose type mentions a
module the file does not reach is held, passed and returned like any
other: `d = facade.make();` with `make: function () -> bx.Secret` checks in
a file that has no `bx`. Naming the type needs the path: `bx.Secret` in a
file that binds nothing from the root of `bx` is "unknown name `bx`". A
type is one by the file that defines it and its name, never by a copy, so
the same type reached through two paths is one type.

### M6. A `pub` signature names `pub` things

The type of a `pub` definition, and the types of the fields of a `pub`
constructor, mention `pub` definitions only. A private definition in one
is an error at the declaration: "`make` is `pub` and its type mentions
`Secret`, which is not". A field path through a private constructor is
allowed, `vector.len` in the `room` of `push`: the type `Vec` is `pub`,
the client never writes the path, `= _` finds it and `grow` returns it.
Every error message prints a definition with its module, `bx.Secret`,
never bare.

### M7. The prelude

A definition of the file hides a name of the prelude, and so does a name
bound by a pattern on a module. `sym = Type;` in a file is that file's
`sym`. So a `pub` added to the prelude breaks no file, which Rust gets
only by edition.

### M8. Removed

- The statement `import` and its three forms; `import` from the reserved
  words.
- In 2.1 and 2.2, "a pattern binding is for blocks only" gains the
  exception: a pattern on a module, which may carry `pub` (M3).
- In 2.9: "A module is not a value", "A binding may not take the name of an
  imported module", "imports come before the first definition", "a module
  is imported by one `import` only", "the roots are tried in the order they
  were given", "a module name is found before a name of the prelude", "there
  is no re-export".
- LUS0006 (an import after a definition), LUS1001 (a binding takes the
  name of a module), LUS1008 (a module used as a value). LUS1002 becomes
  "a path from a root reaches no file". New: a module where a type is
  asked (M2), a `pub` signature that mentions a private name (M6), `pub` in
  a pattern below the top level (M3).
- In 2.3, "a constructor needs no import and no qualified form": `.name`
  needs nothing in scope, as `match.md` says.

## Before and after

```
// rc.lus
import memory (Ptr, Heap, Block, CellPerm, alloc_cell, free_cell, read, write, take_cell, clear_cell);
import pool (Region, Pools, Share);
(Ptr, Heap, Block, CellPerm, alloc_cell, free_cell, read, write, take_cell, clear_cell) = std.memory;
(Region, Pools, Share) = std.pool;

// hello.lus
import effects (Host, puts, open_heap, close_heap);
import vec;
(Host, puts, open_heap, close_heap) = std.effects;
vec = std.vec;

// a facade, std.lus, if the library wants one
pub vec = std.vec;
pub memory = std.memory;

// two libraries with a vec.lus
vec = std.vec;
mine = app.vec;

// a type from a module the file never names, and the error it gets
d = facade.make();          // d: bx.Secret, fine
m = d + 1;                  // type mismatch: expected `u64`, found `bx.Secret`
```

## What is in the library

| what changes                                  | where                       | how many |
|-----------------------------------------------|-----------------------------|----------|
| `import m (a, b);` becomes `(a, b) = std.m;`  | `std/`, `examples/`         | 13       |
| `import m;` becomes `m = std.m;`              | `examples/hello.lus`        | 1        |
| `main` and the tests name the roots           | `Makefile`, test fixtures   | every invocation |
| `Found`, `Holds` become `pub` (M6): `pub binary_search` returns a `Found` | `examples/binary_search.lus` | 2 |

## What each document does

- `lang.md` 2.1: the `import` line goes; `module ::= name { . name }` goes;
  the reserved words.
- `lang.md` 2.2: `import` leaves the list of top-level forms.
- `lang.md` 2.3: the sentence on import.
- `lang.md` 2.9: rewrite as M1 to M7, under the same title.
- `lang.md` 2.10: a module is a value with field paths.
- `lang.md` 2.13: a tuple pattern on a module (one sentence, pointing to
  2.9).
- `lang.md` 5: a field path on a definition whose value is a module
  reduces; a `pub` alias is a symbol alias.
- `lang.md` 6: `prelude` and `machine` are `std.prelude` and `std.machine`.
- `lang.md` 8: the codes of M8.
- `rationale.md` 2.9: rewrite. The decision, the Zig precedent, the Rust
  counter-example, named roots against ordered search, and the list of
  what was tried.
- `rationale.md` 2.13: why every field of a module is named.
- `std/`, `examples/`: the table above.
- `compiler/`: the CLI takes `--root name=dir`; the resolver binds root
  names, walks paths to files, builds the graph and detects cycles from
  paths; the elaborator treats a module as a value with fields and a
  pattern on it as projections; the checker verifies M6; messages qualify
  every definition; `lus dump modules` prints the roots.

## Open

- A file under no root can be checked and cannot be reached. Whether
  `lus check FILE` should require a root for it, or name a root for its
  directory by default.
- M7 on a name bound from a module that is also a prelude name, `(sym,
  other) = std.bag;`, is written and not tested against the compiler.
