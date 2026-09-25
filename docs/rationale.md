# Luminus: rationale

The reasons behind the rules of `lang.md`, under the same section numbers.
`lang.md` says what holds. This file says why, and what was tried and
rejected. It is edited whenever a rule changes; git keeps the history.

Each entry names the decision, then the reason, then what was rejected.

## 0. Principle

**The trusted parts of the checker are listed in section 0.** "`extern` is the only trust boundary" is true of a program and silent about the checker. Binary `Nat`, what the checker knows of cells and arrays, the certificate checker and the instruction table are all believed, and a reader should not have to find that out.

**One word for what is assumed.** A declaration's type says what exists when the program runs, so the word does not have to. The reasons are in 2.2.

## 1. Core theory

### 1.1 Multiplicities

**A multiplicity is a property of a type, and a mark is written only where the type does not say it.** The mark sat on every runtime binder and repeated what the type said: a `u64` was `*` everywhere and a `Heap` was `1` everywhere, 445 marks in the library. The repetition is what forced `Copy(T)`, `Many` and `to_many`: a generic `Option` could not know what its `T` was, so it marked `Some(1 value: T)` to be safe, and every copyable payload came out owned. With the class on the type about forty marks are written, each where it says something: the class of a declared type, `0` on a runtime type that is only a ghost here, a class on a type parameter.

**The class of an applied type is computed after substitution.** `Option(u64)` is `*`, `Option(Heap)` is `1`, `Option(Lt(a, b))` is `0`. A generic body is checked at the class of its constraint, and each instance is what substitution gives. This is the rule of Austral and Cogent, and the `impl<T: Copy> Copy for Option<T>` that Rust derives. What is not known counts as owned, which fails safe: a type variable `T: Type`, a stuck application of a parameter, and a type stuck on a `match` are `1`.

**`0` is written, and a forgotten one fails loudly.** `stored: 0 T` in a signature is a ghost of a runtime type, which the type alone cannot say. Forgetting the `0` makes `stored` a runtime parameter, and every call fails with a missing argument that the message names. It is not unsound.

**The three classes are the states of a content.** A `1` value is used exactly once, and a cell is emptied before it dies. "Used once" is "moved out", "may be used any number of times" is "reading a `*` leaves it full", "never used" is "still full at `}`". Rust's MIR calls a moved-out variable uninitialized, and so does 2.10. One bookkeeping serves both, and 2.10 no longer states its rule twice.

**`const` is a second axis, beside the class.** `0`, `1` and `*` answer how many times a value is used at runtime. "Known by the checker" answers when a value is known. These are two questions. A `0` value may depend on the input of the program, the `items` of a `Vec`, so `0` cannot mean "known". A `u64` may be a constant or not, so the type cannot say it either. The language already had the axis without a name: every `T: Type` is known at each instance, because monomorphization needs it. `const` names it. Crossed with the class, a constant is `*` and known, a ghost is `0` and unknown, a resource is `1` and unknown, and a key is erased at the call and known in the body. Rejected: `0` as the mark of a constant, since `0` has ghosts; `nat(e)` as the mark, which covers integers only; `#` as a fourth class, which is the second axis disguised as the first, and `# Nat` means nothing as a class.

### 1.2 Where marks are written

**Marks are inferred nowhere.** A binding, a loop state and a scrutinee take their class from their type. Inference existed because the mark lived on the binder and a binding had no written one. With the class on the type there is nothing to infer, and an owned binding with no use is the usage error at the binding.

**A definition is erased or runs by the class of its result.** A result of class `0` or `Type` is a lemma or a specification, and every binder is ghost. A result of class `1` or `*` runs, and the three "only works erased" errors are reported where they stand. This replaces "a function with a `1` or `*` parameter is never inferred erased": the parameters carry no mark any more, and the result says the same thing in one place. `0 function` says "erased" where the result's class is not known, as for `nth`, whose result is a bare `T`.

**For a result of unknown class, three kinds of error still mean "erased", and a cycle is a fixpoint.** When nothing is written and the result is a bare type variable, the definition is tried in runtime mode. A runtime use of a ghost, a mention of an erased definition or a `0 function` that runtime code may not call, and a `match` on an erased value outside rule 5 of 1.3 are the kinds that mean "this only works erased". A definition only goes from runtime to erased, so a cycle ends.

**A binding may be `0`, and a result may not.** `x: 0 Option(Heap) = ...` is a ghost binding, which a proof needs. A `0` on a result would be a second spelling of `0 function`.

### 1.3 Rules

**The class is on the type, and `0` on a binder's type says the rest.** A mark on a binder said two things. One was the type's: whether a value of it is copied, moved or has no bits. That moved to the type. The other was whether the value exists at this position, and that is what `0` on a binder's type still says. Rejected: multiplicity variables, `m type (T: m Type)`, which put a variable in every signature for what substitution computes; one type per class, as ATS writes `option` and `option_vt`; named universes, as Austral writes `Free` and `Linear`; a ghost wrapper with explicit coercions, `Ghost<T>` in Verus and `erased` with `hide` and `reveal` in F\*, which puts a call at every use of a ghost; a mark after the type, since a prefix is one position for every form.

**No `Prop` universe; proofs are `0` values.** One concept fewer. What is lost is definitional irrelevance, and it shows where a proof is an argument inside an index: `nth(items, index, in_bounds)` in the result of `get`. Two reads of one index then speak of two proofs. A lemma per such function closes it, `nth_same` in the prelude, and it is proved once.

**`Type` is class `0`; monomorphization.** No runtime type descriptors. That every binder of type `Type` is erased follows from the class of `Type`, and needs no rule of its own.

**In an erased position a cell is its content.** A local was its value to the checker already. A cell of memory is the same, with `.Uninit` as one more possible value, so a proof speaks of `p.val` as it speaks of `x`. Two `Ptr` with equal contents are still two cells.

**A runtime `match` with no branch on an erased value is allowed when no constructor fits.** The value cannot be, so there is nothing to look at and nothing to run: the match is the refutation, as `nth` refutes `Lt(n, .Zero)`. Which constructors fit is what section 2.6 already decides for every branch, so the rule reads that table and adds no new one.

### 1.4 Universes

**Universe levels: one constraint graph, no cycle through `<`, no level polymorphism.** It is the oldest algorithm that works (typical ambiguity in Coq) and fits in a page. Level polymorphism buys the use of one definition at two levels that depend on each other, which no library here does, and costs level variables in every signature of the core. Levels are erased, so a later change cannot reach a running program.

**`X : c Type` is decided by the class of `X`, not by conversion.** The classes nest: `1 Type` holds every `*` type too, so `u64` is a member of both. Conversion is symmetric, and two sorts that differ in class would have to be equal both ways. So a sort converts with another by its level alone, and membership in `c Type` is a separate check on the class. `Option(u64)` has type `Type` and is a member of `* Type`.

## 2. Syntax

### 2.1 Grammar

**`;` ends a statement, `,` separates the entries of a list.** Two rules of punctuation cover the language. A constructor is an entry of a list, like a binder, a field or an argument, so constructors take `,`. A block's last expression has no `;`, because `;` discards (2.7). A definition keeps its `;` whatever its body ends in.

**Tokens: `//` comments, decimal numbers, six string escapes, fifteen reserved words.** The grammar used all of them and defined none. One spelling for each thing: no block comment, no digit separator, no second base. Other bases come with the integer layer if bytes need them. The reserved words are the words of the language, not of its history: `axiom`, `tuple`, `import`, `decreases` and `return` left, and an old spelling gets the ordinary syntax error and no message of its own. `return` stays in the list of things that do not exist.

**A mark is a prefix of a type.** One position for every form: `0 u64`, `1 type`, `* Type`, `0 function`. `*` is not an operator in that position, so nothing is ambiguous.

**Prefixes stand in one order, and a prefix that says nothing is an error.** `0`, `1` and `*` say how many times; `ref` and `mut` say how a cell is lent; `const` says when a value is known. Each composes with the others in the cases the table of the grammar lists. A prefix equal to what the type already says is a mark on the common case, which moving classes to types set out to remove. So `1 Heap`, `* u64` and `const` on a value form are errors, and the library has one spelling.

**No postfix after an expression that ends in `}`.** A `match` has no separator between branches, so `match v { .A { x } .B { y } }` would read `{ x }.B` as a path and `{ x } (a, b) { ... }` as a call. The rule is stated for every expression that ends in `}`, a block, a `match`, a `loop`, a `type`, a `function` with a body and a lambda, so that it is one rule and not one per form. A computed function is bound before it is called.

**References are not in the language; lends are.** A lend is a value of the program that dies at its last mention (4.6). Nothing in the language is a pointer that the program cannot see the owner of.

### 2.2 Definitions

**One word, `extern`, for a name with a type and no body.** Two words were used, `extern` for what exists at runtime and `axiom` for what exists for the checker only, because the types could not tell `flush(host)` from `open_heap(host)`, nor `u64` from `Heap`. With classes on types they can. A function type marked `0` is not in the running program, so `open_heap` is a `0 function` and `flush` is a `function`. A declared type has a size when the backend's table gives it a layout and none otherwise, which is where the layout of `u64` always came from. `0 function` sits where "exists" is decided, on the type. Rejected: `def` as a third word; `0 def`, with the mark on the keyword, which would give `0` a meaning other than "not in the running program"; keeping `axiom` for types only, which keeps two words for one boundary.

**No extern returns `Empty`; `abort` is a definition with an `unbounded` loop.** In an erased position every count is 0, so a proof could call such an extern on the shadow of a `Host`. A definition that may not end is never erased, so its `Empty` only exists where it runs. A `match` with no branches agrees with any usage, which is what lets the owned values in scope stay where they are.

**A top-level name is in scope after it is written.** The library was already written this way. One order to read a file in, and a name that is used before its line is a spelling mistake far more often than a plan. Mutual recursion has the forward declaration.

**No declared or top-level value of class `1`.** A top-level name is unrestricted, so a `1` value there is a fresh resource at each mention, made from nothing (4.2). A module that hands out one resource writes a function, one call and one owner. A declared `1` value is the same token from nothing, spelled `extern`. Rejected: a class-`1` value at the top level, fresh at each mention.

**Recursion is `self` and `Self`; a name after `function`, `type` or `loop` is a label.** Every recursive definition of the library named itself with its own definition name, `add = function add(`, and the name carried nothing. `self` names the innermost `function` or `loop`, `Self` the innermost `type`, as in Rust. A label is for a nested definition that has to reach past the innermost one, and a label no nested definition mentions is an error, so the habit cannot come back and the innermost thing has one spelling. Rejected: `outer = self;` to reach an outer definition, which works but leans on transparency and has no place in a `type`.

**In the size check of a `0 function` every binder of a list counts, whatever its order.** A call gives every argument of a list at once, so a fact stated after the binder it speaks of is the same fact as one stated before it. Ordering by hand would make the writer reorder a signature for the checker's sake.

**A `0 function` that fails its size check keeps its declared type.** The error stands at the declaration, where the mark and the type are. Erasing the declaration as well would make every runtime call of it a second error, LUS4002, that only echoes the first, which is what one error per definition is meant to prevent (section 8). Reporting at the declaration alone and erasing would leave the callers unchecked, and their own errors unseen until the declaration is fixed.

### 2.3 Application and implicit parameters

**The class of the callee decides what a call writes.** A call by position compiles when two arguments of one type are swapped, and keeps compiling when the signature reorders them. A name catches both, and a call with seven arguments reads without its signature, which is what the writer of the call needs. That holds for what runs. A proof does not have the failure: `le_trans(bc, ab)` asks for `Le(a, b)` and gets `Le(b, c)`, and a proof depends on its arguments by construction, so the swap is a type error. Lean's mathlib is the precedent at scale: indices in `{}`, found because the hypotheses determine them, and hypotheses explicit and positional, in thousands of lemmas, with `(h := e)` almost never written. So what runs is named and what is erased is positional. The class says which with no mark: a function is `0` when its result is `0` or `Type`, a `type` and a tuple are `0` when every field is, and that is the line between a proof and a value. The reader reads the class off the callee's type, which the signature shows. What no syntax catches is a wrong specification: `Le(a = cap, b = len)` is as wrong as `Le(cap, len)`.

**An erased callee leaves out a binder that occurs later, where unification can find it.** The class does not say which erased argument of an erased callee a call leaves out, and the old rule answers it: the one whose name occurs in the type of a later binder or in the result. It has two costs. The reader scans the rest of the signature to apply it, and a proof of one shape is positional in one function and implicit in another. Both are the price of having no mark, and both are what Coq's `Set Implicit Arguments` and Agda's `{}` were made to avoid: `nth(_, items, index, in_bounds)` in every type. One refinement: only an occurrence that unification can find counts, the name bare or under a constructor, a `type`, a declared former, a function type, a tuple type, `ref`, `mut` or `[T; n]`, at any depth, and never under a defined function, a projection or an applied variable. So `items` under `length(items)` in the type of `in_bounds` leaves `items` positional in `nth`, and no binder is implicit and never inferable. The rule stays textual: it is read off the signature, not off what the checker did.

**Type formers follow the same rule.** `Vec(items)` finds `T` from `items`, as `Eq a b` finds `α` in Lean, and `Vec(items, A = mine)` names the allocator when the default is not wanted. A type former is an erased function, and an exception for it would be the one exception of the rule. `Vec(items, T = u64)` stays allowed for a writer who wants the element type on the line.

**Runtime entries first in declaration order, erased entries after.** Swift fixes the order of labelled arguments (SE-0060) so that one call looks the same in everyone's code and a reordered declaration breaks every caller. Here the reason is stronger: the order of the runtime binders is the layout and the order in which arguments are passed. The erased entries have no layout and are the exception, written when inference fails or the writer wants them shown, so they go after, in declaration order among themselves. Ada requires the same, "positional associations shall precede named associations". A call that gives the same arguments has one spelling. This replaces the rule that an argument by name may stand anywhere.

**The label is on the left in every list: `name = e` in a call, `name = pattern` in a pattern.** Rust and JavaScript put the field on the left in both, `Point { x: a }` and `const { read: rd } = memory`. The left of `=` is the name of the slot and the right is what stands in it, a value or a pattern, and `=` reads as "is" on both sides. `:` was tried and does not do: `:` is followed by a type everywhere, and it is the token by which the parser tells `(got: T, same: Eq(...))`, a type, from `(got = found, same)`, a pattern. `=` already split value from type in a binding, `x: T = e;`, and in a loop state.

**A bare name is the pun on a named binder, and a lend on a path is written by name.** `f(x)` for `f(x = x)` removes the most common repetition, and a pun in the wrong slot is never silent: a named slot is never left out, so the slot it was meant for is "missing `name = ...`". An implicit binder has no pun, so a bare name never fills one by accident. `ref x` and `mut x` are the pun on a binder named `x`. A lend on a path has no name to pun on, so it is written like any argument whose value is not the variable of that name: `buf = mut buf.val`.

**One name per binder.** Swift, Hylo, Gleam and Crystal let a binder have a label and a different internal name; Zig, Kotlin and Carbon do not. The uses are a call that reads as English, `insert(x, at: i)`, which Carbon's issue 509 rejected on purpose, and renaming a parameter without breaking callers, which is the silent change the labels exist to break. A parameter's name already stands in the dependent types the caller reads. Rejected: an external name per parameter.

**What was tried for telling named from positional.** A per-binder `_` with the label as the default (Swift, Hylo); a per-binder word with position as the default (`named` in Zig's issue 479, Kotlin's KEEP-0439, Carbon's issue 505); a sigil on the labelled binder (OCaml `~x`, Raku `:$x`); a separator in the list (Python `/` and `*`, Julia `;`); a bracket group (Dart); a trailing colon (Ruby). The last three force the labelled binders to the end, and a dependent signature cannot do that: `ab: Le(a, b)` comes after the `a` it mentions. Every mark was dropped for the class. Rejected with them: `= _` on a binder and the count rule for a call, which took six sentences of exceptions and gave a call whose order differed from the declaration; `_ name` on a binder, a mark on most binders of the library and a third meaning for `_`; `@name`, after Lean's `@f`, which is an operator on the call and not a mark; `&` after the colon; every argument named everywhere, because a label distinguishes positions and `.Succ(n = k)` and `Le(a = x, b = y)` have none to distinguish, which is why Swift's guidelines omit the label when arguments "can't be usefully distinguished" and why Smalltalk's unary messages carry no keyword; `Ctor { }` against `Ctor( )` per declaration, as in Rust; a threshold by count; a label forced where two binders have the same type, which a reader cannot decide by eye under dependent types.

**A written default, `name: T = e`, on a binder the call leaves out.** It covers what the checker cannot find and the writer can write once. The fuel is the case: every caller of a function with a fuel wrote `wf_nat()`, a value that says nothing, and the checker has no rule that finds an `Acc`. With `fuel: Acc(Nat, Lt, m) = wf_nat()` the caller writes nothing, and nothing about `Acc` is built in. Python, Kotlin and Swift spell a default this way. Rejected: a rule that finds `Acc(Nat, Lt, n)` as `wf_nat()`, which builds knowledge of `Acc` into the checker, and only for `Nat`.

**A default goes only where nothing of it runs.** A default is allowed on a binder of class `0`, on a key, and on any parameter of an erased callee. A left-out ghost has no bits; a key is chosen by the checker and compiled in (2.15). `cap: u64 = 16` would be an expression evaluated where no call writes it, against "what you read is what runs". A `type` is an erased callee, so `A: Allocator(id) = memory.malloc` in the type of `Vec` is allowed although `Allocator` is `*`: nothing of a type runs. A call inside the definition's own cycle does not take the default, because a fresh fuel would not be a piece of the old one. The cycle is the one of mentions in the text, computed before elaboration, so it never depends on what the checker inferred.

**A defaulted binder of an erased callee is positional too.** It is written by value in its place, or by name, or left out; once one is left out, the ones after it are written by name. Type formers are erased callees, and `Ptr(u64, static)` is written far more often than a call that skips one default among several, so the common case keeps its short form, and the rare one names what it gives.

**A hole never runs.** `_` in a runtime position is an error that shows the value unification would give, so the program writes it. A runtime hole was unification only and never guessed, and it was still a value that runs and is not written. It could hide work, computing an address that nothing names. It could consume an owned value that no line names, so the error for a second use pointed at a use nobody wrote. And it moved with the types: change a signature, and the same `_` is another value while the call reads the same. No systems language infers a value that runs. Rust has `_` in types and patterns only; Haskell's `_` in an expression is a typed hole, always an error. Scala's implicit values and Haskell's dictionaries show the cost of values that run and are never written. Agda, Coq and Lean fill `_` anywhere, and they are proof assistants, where what runs is not the point.

**Constructors omit type parameters.** Otherwise every `.Nil` needs its type.

**A constructor is `.name`, found in the type that is expected or matched; its full name is `Type.name`.** A bare name that is a constructor when the type has one and a variable otherwise is the rule Rust guards with a deny-by-default lint, and Lean 4.10 added a linter whose message is "write '.nil' (with a dot) or 'List.nil'". Swift, Zig, Lean and Dart resolve `.name` in the expected type, and C# decided that target-typed member access always uses the leading `.`. Their troubles came from looking through wrappers (Swift's `.none` on `Foo?`), from extending the dot to static members (Zig's decl literals), and from overloading. None of the three exists here: the type is the former exactly, with no look-through. The full form `Type.name` is written where nothing gives the type, and the dot elides the type as the type parameters were already elided. Two types may share a constructor name, and a constructor needs nothing in scope. A bare name is never a constructor, so a misspelling is an unknown constructor and not a new variable. Rejected: the bare name resolved by the type; `.name` reaching anything but a constructor; `Type.name` as an error where `.name` resolves, since moving an expression into a binding with no type would then turn an error on and off.

**Pattern unification, plus argument by argument on stuck calls for erased unknowns only.** `vec.lus` needs `append(left, right)` solved against a known `append`, and two checkers would disagree on it. The extra step can pick one solution among several, which is harmless where nothing runs and is never done where something does.

**The extra unification step is taken last, first equation in source order, left to right, never undone.** Two checkers would disagree otherwise. Backtracking would find more solutions and make the result depend on the search. A fixed order gives one solution or one error, and the error names the equation.

**A `match` and a `loop` whose type is unknown are checked after the other arguments.** Both take their type from where they stand, as a constructor or a lambda does, so they wait for the neighbours that fix it.

**An equation that waits to the end is "cannot infer", not a mismatch.** It waits because an unknown is open, and nothing showed its two sides different. "Type mismatch" between two types with unknowns in them sends the writer to repair a type that may be right. "Cannot infer", at the hole or the call that made the unknown, with the waiting equations, says what to write: the argument by name.

**An unknown that stands for a runtime argument never takes the extra step and is solved only by what holds where it stands.** In the branch where `b` is `a`, `?m = .Succ(a)` and `?m = .Succ(b)` are the same equation, and outside it they are two programs. An erased unknown may take either: it is checked and never runs. A runtime one that takes either makes what runs depend on how an equation was spelled. So it waits, and "cannot infer" asks the writer for the value. The rule outlived the runtime hole: the elaborator still makes an unknown for a runtime argument before it checks it.

**Two lambdas are the same when their binders are.** A lambda's binders are its type. Binders are compared as those of two function types are: their types, whether `0` or `1` is written, whether they are implicit, and whether they are keys, since each of these changes what runs or what is compiled. Defaults, the role of a binder in a call, and names are how a call is written, and they are not compared. Then the bodies are compared. Rejected: comparing lambdas by their bodies only, which calls two functions equal whose types differ; a second checker written from the text did not do it, and the text says which is right.

### 2.4 Inductive types

**One `type` construct, constructor result type optional.** Record, variant and empty are the same thing with one, many or no constructors.

**A `type` has the class of its fields, and a mark before `type` declares it.** The class is structural: `0` when no field is `1` or `*`, else the largest class of its fields. That is `Option(T)` having the class of `T` without a word. A mark declares the class where the structure gives the wrong one: `0 type` for a specification over runtime types, `List` and `Lex`, whose fields are data the program never holds; `1 type` for a resource made of copyable data; `* type` for a tag that runs, `Dec`. A stuck application in a field counts as `1`, so a proposition over an abstract relation says `0 type`. A declared type writes its class in the place of `Type`, and bare `Type` there is an error: a declaration has no body to read the class off.

**`Self` names the type; a label reaches an outer one.** The reason is the one of `self` (2.2). The label is a name, never `Self`, which is reserved.

**`Self` inside another former: polarity is computed for a `type`, and a declared former is positive in its `Type` parameters only.** Coq and Agda compute it for nested inductives, and Agda lets a postulate declare it (`POLARITY`). Here the declaration already is "what the checker assumes", so it needs no annotation, and for `Ptr` it is true. Any other argument is rejected: a shared handle whose content could be its own type could hold its own last share and strand its content.

**Inside a constructor only the parameters of the type are names.** A field of a constructor is kept under the parameters, which every value of the type shares. An index differs from value to value, so its name in the header could only mean a hidden field of each constructor that uses it. Hidden fields are what this language does not have: the constructor writes `k: Nat` and the reader sees it.

**Constructors are separated by `,`.** A constructor is an entry of a list, as Rust's `enum { A, B(u32) }` and Zig's `union(enum) { a, b: u32 }` write it. With `;` the body of a `type` read as a block, and a block is another thing (2.7). Rejected: `;` after a constructor.

### 2.5 Functions

**A function type is `*`, or `0` when its result is `0` or `Type`.** A function value is a code address, always. A lambda captures erased variables only, so it is an address like a named function, and there is nothing a function value owns. So `1 function` has nothing to use once and is an error, and `* function` says what the type already is and is an error too, as every redundant prefix is. The reasons are in 4.5.

**A function with a `mut` parameter runs, whatever its result.** `fill -> Eq(buf, [value; nat(n)])` has a fact as its result, and by the class of its result alone it would be erased and its write lost. It writes, so it runs, unless it is written `0 function`.

**A `function` without `->` has no value.** A function that only reads what it is lent and makes nothing, `puts(ref host, "hello")`, has nothing to return, and a call of it is a statement. It is not class `0`, so it runs.

**Lambdas stay in runtime code, and capture erased variables only.** Most of what a body uses in this language is erased context: indices, invariants, the facts a hole reads. A named function has to restate each of them in its signature. A lambda captures them, and a `0` capture costs nothing. What a lambda needs at runtime goes in as state (4.5).

**A lambda binds no `self`.** A lambda takes its type from context and does not recurse. Inside a lambda, `self` is the enclosing function, which is what every lambda of the library wants: `acc(function (lower) { self(lower) })`. A function that recurses on itself is written with a declared type.

**A lambda's parameter list is positional, and a call through a value writes the names of its type.** A lambda has its types from the expected type beside it, and it names its binders as it likes. A call through a function value is a call to a runtime callee, and the names it writes are those of the type the value has where it is called: `f(acc, item = x)` for `f: function (acc: S, item: T) -> S`.

**A body belongs to the nearest `function`.** `function (x: A) -> function (y: B) -> C { ... }` has two readings and a parser has to pick one without looking at types. The inner one is what a reader expects of a closing brace, and a block around the result type says the other, as `{ e }` groups everywhere.

### 2.6 `match`

**The motive is the expected type, and every branch has `Eq(T, e, c(fields))` as a hypothesis.** `match e as x return T` was Coq's `as`/`return` without `in`. Coq itself needs the convoy pattern and `Program` to live with it: `Program` rewrites every `match x` to carry `x = pattern` into the branches, and says that without it "reasoning is very limited". F\* gives every branch the equation between the scrutinee and the pattern. Lean's `match h : e`, Agda's `with ... in eq`, Idris's `with ... proof eq` and Equations' `inspect` are opt-in spellings of the same fact. Here the fact is always there. A written motive that differed from the expected type was a cast only `match` could make, and the library never wrote one. With no expected type the motive is an unknown made outside the `match`, as Lean 4 does, failing only when a branch depends on what it bound. Rejected: a written motive, as `as name return T` or as `->` on a `match`; a name for the scrutinee's equation, `match s = e` or `<-`, since the hypothesis is always in scope and is read without a name.

**The hypothesis of a branch is an erased binder of the branch.** `Program` builds it by giving the motive one more premise and applying the `match` to `.Refl`. That turns every runtime branch into a function of its hypothesis, a lambda that captures the branch's context, which section 5 would have to undo. An erased binder of the branch is in scope in its body and costs nothing.

**A scrutinee that is not a path is abstracted in the expected type only.** The branch hypothesis says what the scrutinee is in every other type in scope, so abstracting there buys nothing that the hypothesis does not give. Each abstraction is a check that can fail, which Agda reports as an ill-typed with-abstraction and Lean as "motive is not type correct", and an entry that stays unrefined is named when an error fires.

**A stuck index equation is a hypothesis of the branch, and `absurd()` closes a branch that cannot happen.** The helper function that took the index as a parameter was what Equations builds for `with`. Goguen, McBride and McKinna show that the branch type before unification simplifies it, the one that carries the index equations as premises, is always derivable; keeping the stuck equation as a hypothesis is that unsimplified form. Coverage still depends on unification alone, so a stronger 3.1 never changes which branches a `match` needs. Unification stops at the first open equation, and that one and every later one become hypotheses. There is then no `Eq(T, e, c(fields))` for the scrutinee: it would be heterogeneous, `e` and `c(fields)` at two types, which is what Coq uses JMeq for. `absurd` is the prelude's function from `Empty`, Agda's `⊥-elim` and Lean's `absurd`. It is a runtime callee whose `e: Empty` is class `0`, so the call leaves `e` out and 3.1 decides it as an `Empty` goal: `absurd()`. Rejected: the helper function; a sixth unification rule for `add(t, k)` with a literal `k`, Lean's offset rule, since `add` recurses on its first argument, so `add(t, 1)` is not `.Succ(t)` by computation, and a rule of the unifier has to be an equivalence; the hypothesis gives `Eq(Nat, t, m)` from `Eq(Nat, add(t, 1), .Succ(m))` by 3.1.

**Index unification has five rules.** "A branch that cannot unify is omitted" and "a branch that can never be taken is an error" both need an exact answer. An incomplete procedure that guesses is unsound one way and rejects good code the other. The rules are Agda's without its extensions. What they cannot decide is now a hypothesis, and never a guess.

**`pattern as name` names the whole value a pattern takes apart.** OCaml, Gleam and Python write the name after the pattern, and PEP 635 gives the reason: "consistent data flow from left to right", value into pattern into name. Rust removed bindings after `@` before 1.0 for soundness and restored them in 1.56 with the rule that a value is never moved into two bindings; GHC documents that its `@`-patterns "are not linear". Here the rule comes from 2.10: using the name is one use of every field. Rejected: `@`, which would do and reads less plainly; `as` at the head of a `match`, which named the value unrefined, which `x = e; match x` already does, and which a reader of Coq takes for the motive; `name = pattern` for `as`, since inside a list `name = pattern` is the field `name` taken apart by `pattern`, so it cannot also name the whole. Erlang chains `Whole = {A, B} = f()` safely only because `=` is its only match operator.

**A branch is `pattern { stmt* }`.** Every other body in the language is a block after a head. One body form, the token `=>` goes, and no separator is needed between branches.

**A catch-all that covers exactly one constructor is an error.** OCaml's warning 4, C's `-Wswitch-enum`, Swift's `@unknown default` and Rust's `non_exhaustive_omitted_patterns` all repair a catch-all that hides a constructor added later. With `as`, a catch-all for one constructor is a second spelling of that constructor's pattern, and `.C(_, _) as whole` says the same with the refinement. A catch-all for two or more stays: it is the only way not to enumerate. A misspelled constructor is an unknown constructor and lists the type's constructors, since a bare name is never one.

**A scrutinee is taken apart at the class of its type; any other expression is bound first.** One rule for `match e`, `pattern = e;` and a path. A catch-all names the value and does not compute it twice.

**A constructor has one branch, and a nested pattern covers its type alone.** The core stays one level, and nesting is expanded into chained matches. Branches that overlap on a constructor (`.Succ(.Zero)`, `.Succ(.Succ(k))`) need a pattern matrix, whose output no longer looks like what was written. One branch for each constructor keeps the core `match` the source `match`, and the writer of the inner case analysis sees it as a `match`. Or-patterns and guards were rejected for the same reason: each gives a constructor more than one branch.

**A pattern on a runtime value follows the order of the declaration, and names its fields.** The layout is there too, so a pattern reads in the order a value is written (2.3). A field the pattern leaves out stays in the value. Rejected: free order in a pattern on a runtime value.

**A branch that never returns counts what it reads and is excused only what it leaves.** The excuse is for an owned value the branch does not consume: control never gets past `abort`, so nothing is lost. It is not an excuse for what the branch does read. A read there runs, so it is a use on that path, and it adds to the uses before it on the same path. Rejected: leaving such a branch out of the count altogether, which let a `1` value consumed once before the branch and once inside it pass, a double free on the way out.

### 2.7 Blocks

**`;` discards, and a block's last expression without `;` is its value.** Every statement ended with `;` and the value of a block was its last statement, so there was no way to write a block worth nothing. A function that only reads what it is lent needs one, and the branch form `pattern { stmt* }` put `{ e; }` around every one-expression branch. Rust's rule answers both: `{ .Zero }` is a branch worth `.Zero`, and a body that ends in `;` has no value. Rejected: keeping "the last statement is the value" and adding a form for "no value", a second spelling of `;`; inferring "no value" from the expected type, which makes `{ e; }` mean two things by context.

**Pattern bindings, with and without `else`.** Most nesting came from taking apart types with one constructor. Both forms are defined by `match`, so the core does not grow.

**`x = e;` writes the cell, and nothing marks a binder mutable.** A binder of a type with a size is a cell (2.10), and a write to it is in the text where it happens: `x = e`, `x.f = e`, `x[i] = e`, `f(mut x)`. `let mut` exists in Rust because `v.push(1)` hides a write, and nothing here hides one, so a mark on the binder would say the same thing a second time in another place. A write that changes the layout is a new cell with the same name, and only a local may do it. Rejected: `mut` on a binder.

**Order is textual.** A block is the only sequencing construct. A capability is lent and gives nothing back (4.2), so no token threads the order from line to line.

### 2.8 Termination

**No keyword for non-termination on definitions; the loop says `unbounded`.** Totality is still the default and dropping it is still visible, at the loop that drops it. Whether a definition may not end follows from that and is inferred. Writing it on every caller up to `main` added nothing. Rejected: `unbounded` on a function; a function that recurses without a proof is the error that says to write a `loop`, so the stack grows only where a proof bounds it.

**No `decreases`: termination is structural, on a parameter or on a fuel.** `decreases m` was sugar for a state `fuel: Acc(Nat, Lt, m)` that started at `wf_nat()` and that every call passed as `below(_)`. The prelude already wrote that by hand, so the language had both spellings side by side. The keyword covered `Nat` and pairs of `Nat`; the general case, any type and any order, had no sugar and needed none, because the one rule of the core, "every self call passes a piece of a parameter", already accepts `fuel.below(p)`. So what the keyword hid is written, or found by the checker. Nothing of it runs: `Acc` has one `0` field, and the lemmas are class `0`. Rejected: `decreases = m` as an entry of the state list, sound as sugar, but an `=` that gives a type index and not a value.

**The checker tries structural recursion, then an inferred fuel, then refuses.** Structural recursion searches nothing, so the common case pays nothing. When it fails, the checker tries the fixed list of measures and synthesizes the fuel as the old translation did; the list is finite and each check is decided, so this is a hole like any other. When both fail the error shows what was tried, the counterexample, and the two ways out. A missing proof is never silent. Rejected: the inferred measure for loops only. The fuel is erased, so a function runs the same with it, and the one consequence, that the checker does not unfold the function past the fuel, is the same with a written fuel.

**A fuel found for a function is not part of its type.** A caller sees the declared parameters only, so a function whose fuel is found keeps its type, and the fuel is a parameter of an inner recursion that starts at `wf_nat()`. A written fuel is a parameter, part of the type, with a default that starts it. The written one is there to be read.

**What may not end is never erased, as an expression too, and a mention counts like a call.** Both gaps gave a closed proof of `Empty`: an `unbounded` loop in a binding with no runtime use never ran, and `apply(spin)` mentions `spin` without calling it.

**`Acc` over any order.** `Acc(T, less, x)` with `Lex` and `wf_lex` gives lexicographic measures as a library, which is how Coq and Lean do it. Two measures are written `fuel = wf_lex(...)`; the order of the program's own is one lemma of the same shape.

**"A piece" is defined by patterns, paths, transparent bindings and applied function fields.** It is what stops erased code from proving `Empty`, so it cannot be a sketch. The definition is the syntactic one of Coq's guard without its special cases. What it rejects takes a fuel, which is the general tool. The core checks the recursion and keeps it, because the backend needs the function as written.

**A binding whose value may not end runs where it is written.** The value runs, so what it returns exists, whatever the class of its type. An owned result is used like any other, and dropping it without a word would be the one silent leak in the language. `match absurd { };` is one line.

### 2.9 Modules and visibility

**`pub` per name and per constructor, private by default.** Resources only leave through exported consumers.

**A module is a value whose fields are its `pub` names, and there is no `import`.** `import` had three forms and was about to get two more, `as` for two folders that hold a `vec.lus` and `pub import` for a re-export, each a rule of its own. Meanwhile `pub Box = bx.Box;` already passed the checker: re-export by definition existed, and the rule that forbade it could not be enforced without one more rule. A module as a value is Zig, where a file is a struct and `std.zig` is a list of `pub const mem = @import("mem.zig");`. Zig removed `usingnamespace` for three reasons that are ours: a reader finds where a name is defined, the names of a namespace are known from syntax alone, and namespaces are good.

**A re-export is a definition.** Go, Oberon and Ada re-export with a plain alias declaration. Rust's `pub use` is the one that went wrong, because it sits on a tree of private modules and makes "is this public?" a question about every `pub use` on the way. Files here are flat, so the alias says on its own line where the name comes from.

**A root has a name, and a path starts with it.** Roots searched in order, first hit wins, is the `-I` of C and the problem OCaml added `-H` to fix. A path that starts with a root says which library it means, as Rust's crate names, Go's import paths and Lean's `Mathlib.Foo` do, and two roots with a `vec.lus` are `std.vec` and `app.vec`, so `as` has nothing left to do.

**A pattern on a module names its fields, in any order.** A `pub` added in the middle of a file must break no client, which is the hazard Cargo documents for glob imports, so no field of a module is positional. A module has no layout, and its fields are only ever taken apart, so the order of a runtime value does not apply to it: the one exception to the order of 2.3, with its reason. A form that takes everything would make adding a `pub` name a breaking change and hide where names come from.

**A definition of a file hides a name of the prelude.** So a `pub` added to the prelude breaks no file, which Rust gets only by edition.

**A `pub` signature names `pub` things.** A client has to be able to name every type a `pub` definition hands it. The check is at the declaration, where the mistake is.

**No prefix on exported names; the module qualifies.** `vec.push` and `chain.push` do not collide, as in Go and Zig. A file takes the names it wants bare with a pattern on the module.

**The module is the namespace, and there are no methods.** Methods were designed in full: `Type(head).name = expr;` in the type's module, `x.name(args)` for a receiver, type parameters by name, one namespace per type. Against the plain form the calls read the same, `vec.size(ref numbers)` and `numbers.size()`, the definitions repeat the parameters of the type on every function, and the module is already the namespace. What methods bought was chaining, and it cost the most complicated chapter of the language. If iterators want chaining, the answer is a pipeline operator. `.Ctor` and `Type.Ctor` name constructors, not functions, and stay.

**What was tried for modules and dropped.** `import` kept as a statement with `as` and `pub import`: two more forms for what a definition and a pattern do. `import` as an expression, `vec = import std.vec;`: one keyword for the root name to carry. `self.helper` for a sibling file: a second way to reach the same file, and a word; a file names its sibling through the root, as Rust's `crate::` does. A root as a value, `s = std;`: its type is the whole library, and the graph stops being readable before checking. A module that a local may not shadow: a local hides a top-level definition everywhere else, and `vec = std.vec;` is one. A pun only on modules: one spelling, `(a, b)`, would have meant position on a tuple and name on a module; a field is now named by its binder on both. A visibility level between private and `pub` (`pub(crate)`, Ada's child packages, Go's `internal/`): each hangs on a layer above the file, which the language does not have.

### 2.10 Cells and paths

**Every binder of a type with a size is a cell, and the checker keeps its content.** Reading one element of a `Vec` was nine calls that threaded a permission by hand around one load, and the permission, the address and the content were three variables for one thing. What the checker needs of memory is not where a value lives, which is the backend's, but which cell it is: two `u64` that are 7 are one value, and two cells that hold 7 are two cells. The identity matters in four places: `join` has to know that `right` starts where `left` ends, in the same allocation; `free` has to know the `Ptr` is over this allocation, from this allocator; a reader has to know which cell stays read-only while it lives; and a linked structure stores an address as data. Everything else is about content. So a `T` is content, `Ptr(T, id)` is content held by an address, and `ref T` and `mut T` are content held by an address for a while. The variable names the identity. This is `pts_to r v` of Pulse and `PointsTo` of Verus with the assertion folded into the variable, and `T @ l` of ATS with the `l` implicit.

**The content is a value the checker keeps, not a type.** `x: u64 = 7` is what a local already is: a type and a value, the value transparent to the checker. A cell of the heap is the same with `.Uninit` as one more value. At a boundary the value is not known and a fact says it, `buf_ok: Eq(buf.val, append(items, [.Uninit; spare]))`, as every other value is spoken of. The checker keeps it as an erased twin of the cell that the program cannot name. Rejected: the content as the type, which reads as a singleton type; `@` and `at` as a former "content at address", a word nobody needed to see; a `Buf` record of an address and a permission, which is what `Ptr` now is.

**`Cell` is the hidden state and `Ptr` is the pointer.** `Cell(T)`, `Uninit` or `Init(v)`, is Verus's `MemContents<T>` and CompCert's `mem_contents`. Nobody writes it, so its name is for messages and lemmas. `.Uninit` is C's and Rust's word, a constructor found by the expected type, and never a runtime value: `x = .Uninit` would drop a resource. Rejected: `Cell(X)` as the name of the owning pointer; `Content`, `Contents` and `Slot` for the hidden sum; `()`, which does not exist and would gain a third meaning; `empty`, which costs a reserved word; `.Empty`, which reads as the type `Empty`.

**The pointee is a field, `val`.** Every language has a step for "the cell this points to". A coercion, "`p` is its content where a `T` is expected", has no answer for `Ptr(Ptr(T))`: `pp` where a `Ptr(T)` is expected is the word or the content, and nothing says which. A named field has OCaml's `ref`, literally `{ mutable contents }`, Swift's `pointee`, Ada's `.all` and Kotlin/Native's `pointed` behind it, and adds no syntax: `pp.val.val` is two field steps. Rejected: a coercion from `Ptr(T)` to `T` by the expected type; a `*` operator, postfix `.*` as in Zig or prefix, since `*` is the mark of the copyable class, and a prefix forces `->` and `(*p)[i]`; Sethi's remark in Ritchie's history of C is that C would be simpler with indirection as a postfix.

**One `val` is implied under `.f` and `[i]`, and only one.** Go, Zig, Odin, Nim, Ada and Oberon imply exactly one dereference under a field or an index, and none stacks it. Rust implies any depth through `Deref`, and its known troubles come from there. "It hides a load" does not reach here: a `Ptr` has no member but `val`, so `vector.buf[i]` can be nothing but a load, and no code is inserted. `p[i]` is inside the array, never an offset from `p`, because a `Ptr` has no arithmetic, as in Zig and Go. The shortcut can be removed later without touching anything else; the opposite is not true.

**`[T; n]` and `Ptr(T)` are two formers.** A cell of the heap is `Ptr(Node)`, an array is `Ptr([T; n])`, an array of pointers is `Ptr([Ptr(Node); 8])`, and a stack array is a local `[T; n]`, with no special case among them. `alloc` and `alloc_array` are two names because the backend computes two sizes. Rejected: `Cells(T, n)` with the array in the former, which needs an elision of `[0]` for one cell and mixes "how many" with "how held"; `Array(T, 1) ≡ T`, which makes the former non-injective and gives unification two solutions; one `alloc` over `[U; nat(count)]`, whose size reads a runtime variable, as C's variably modified types do, with a hidden read and, in C, an unchecked product.

**The right to free is the `Ptr`, which is `1`.** A separate `Block` was kept for three reasons, and each is gone. It made "a `Ptr` without its `Block` can be written but not freed", which `mut T` now says. It let `split` give two cells with one receipt, which `.Part(k, o)` in the type now says. It named the allocator, which the index `id` now does. What has to stay is the linearity, and it stays because `Ptr` is `1`. So the class of `Ptr` is `1`, and an early reading of it as a copyable word is gone. Verus's `Dealloc`, lambda-rust's `†l…n` and Pulse's `Vec.free` each keep the same thing linear or unique. A `Ptr` is a word either way, so nothing is paid. Rejected: `Block` as a separate value, as a field, and as a `0` fact. A fact outlives the free: allocate 10 cells at `b`, keep the fact, free, allocate 20 cells with `b` inside, split off 10 cells at `b`, and `free(b)` checks against the stale fact and frees an interior pointer.

**`Ptr(T, static)` is `*`, by a rule of the checker.** Nothing frees static memory or a device register, so there is no right to free to keep linear. Two copies must not move one `1` out twice, so `T` is `*`. Hardware changes the content without a write, so the content is never known, a read is a stuck term, and a write needs nothing. `Ptr` is declared with one class; the exception for `static` is the checker's, as `val` is.

**A piece says its offset and its allocation's length, and every `Ptr` carries its allocation's identity.** A `join` that takes any two parts types `join(l1, r2)` for pieces of two splits: the checker then believes the joined cell holds one content while memory holds another, and a `1` value is read out of garbage and freed. A `join` whose wholeness is free mints `.Whole` from two parts of a larger allocation, and `free` on it frees while the rest is alive. So a part is `.Part(k, o)`, `join` asks for `.Part(k, o)` beside `.Part(k, add(o, m))`, `whole` asks for `.Part(k, 0)` of length `k`, and every `Ptr` carries the identity of its allocation as a hidden erased index, as a lend carries its cell. Pieces of two allocations never join, and `join` asks for one identity by unification. The offsets are readable and make `join` a plain unification. Rejected: `join` without offsets. `join` is the word of Pulse, Steel, Verus and VeriFast; `glue` was rejected for having no precedent.

**`split` is an instruction, `join` and `whole` are functions that emit nothing.** `split` is an addition. `join` and `whole` return a `Ptr`, which has a size, and a `0 function` may not hand a sized value to runtime code (2.2). So they are ordinary functions that the backend's table knows and lowers to nothing, and the rule of 2.2 keeps no exception.

**`move_array` takes the count at runtime.** It is `memmove`, which needs the number of bytes, and the length `n` of the arrays is erased. So it takes `count: u64` with the fact that `nat(count)` is `n`.

**A `*` cell is `.Uninit` where `.Uninit` is asked.** A `*` content may be forgotten, so `free` of a `*` cell needs no write first, and `move_array` into a `*` array needs no clearing. The checker forgets the content as a ghost step before the call and closes the fact. It never decides `Eq(.Init(v), .Uninit)` true, which would prove `Empty`.

**No third cell state.** A `.Out` state for a cell taken out of an array breaks `move_array`, which returns the source at `[.Uninit; n]` whatever it held: an `.Out` cell would come back `.Uninit` while its taken-out permission is live, two owners of one cell. Taking a cell out is `split` twice. Rejected: `.Out`; `calloc` as a way to have no `.Uninit`, since zero bytes are a value of few types and a `1` cell still has to be empty to be freed.

**A write to a path leaves the whole well typed.** After `x.f = e` the content is the constructor applied to the fields as they are now. When a later field's type mentions `f`, as `buf_ok` mentions `buf`, and 3.1 does not decide it still holds, the write is an error that says to take the record apart. The checker never keeps a record whose fields disagree. Writing a field of a record whose content is `.Uninit` is refused: nothing in the library needs it, and a record built field by field in memory has no whole to check until the last field is in.

**`x[i]` and `x[j]` are one cell unless the checker decides them apart.** A lend on one beside a write to the other is refused unless 3.1 decides `i ≠ j`. Guessing apart would let a reader see a write; guessing equal would refuse a swap that the arithmetic proves safe.

**After a `match` or a `loop` statement, the content of a cell is the join of what the branches leave.** When the branches leave the same content, that is the content after the statement; when they differ, it is unknown. A content per branch after the statement would need a case split at every later read. A program that needs the value writes the `match` as an expression, and its value says it.

**`Ptr(T)` is typed, and a record in memory is its fields in memory.** `p.next` has to be one load. Without it a field is read by reading the record, which costs instructions and needs the whole record copyable. As a library it takes one hand-written declaration per record saying where each field is, and a wrong offset there is a memory bug in the trusted base. VST (`field_at`) and RefinedC build it in for the same reason. The cost: the checker knows `Ptr` and `[T; n]` by name, and field order is a commitment, as in C.

**Record update is gone.** `v.field = e;` followed by `v` says the same, with no special rule for a listed owned field.

**Field paths, with usage counted per path.** Taking a record apart and building it again to touch one field was most of the text in `vec.lus`. A record is its fields, so ownership splits by field, and a path is counted as a state of its own.

**The core has projection, and paths are projections.** A path inside a type, as in `Lt(nat(vector.len), nat(vector.cap))`, has no block to put a binding in, and a binding changes what the checker knows about `v` while a read of one field should not. Projection without an eta rule is the small addition: it computes on a constructor and is stuck on a variable.

**The core has no eta rule for records.** The other way was to make every record equal to its constructor applied to its fields, in the conversion check. That is a rule in the trusted core for the sake of a line, and the line, a pattern binding, says what the program relies on.

**A module is a value with field paths.** `std.vec.push` is the path of 2.10 on the value of 2.9, and nothing new.

### 2.11 Literals

**Literals typed by expectation; `nat(literal)` reduces.** Removes the `zero_u64`/`nat_zero` declarations and their casts.

**`Nat` kept in binary by the checker.** Needed by decided arithmetic, and it turns `pow2_64` from an extern into a literal.

**`[a, b]` and `[e; n]` are typed by the expected type, and `[e; n]` needs `e` copyable or `.Uninit`.** One literal serves `List(T)` and `[T; n]`, as a number serves `Nat` and `u64`. `n` copies of a `1` would be `n` copies of one resource.

**The externs of `machine.lus` join the names the checker treats specially.** They have equations, and the checker reduces them on literals as it reduces `nat(literal)`. The reasons are those of `const` (2.15).

**A string literal is a `ref Str`.** It is static data read in place, a frozen reader (4.6), and `Str` is the bytes (section 5).

### 2.12 Operators

**Operators for machine integers only, fixed table.** Each is one instruction and none can be a user call, which was the reason operators were left out. `+` compiles only with a proof that it fits.

**An operator in a block's tail expression is hoisted after the block's statements.** Its equations then stay in scope where the names it mentions are: `.Some(x) { x + 1 }` binds the sum inside the branch. A block with no statement is transparent, so `{ upper - lower } / 2` hoists as `(upper - lower) / 2` did, and the equation stays a hypothesis for the rest of the statement, which a measure reads.

**Integers: one type per width, no implicit conversion, `Int` in the prelude, wrapping by name, `*` for the product.** C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none. Wrapping is rare, so it is `add_wrap_u64` and not an operator. `*` cannot be confused with the mark: the mark is a prefix, and the product stands between two operands. `/` and `%` by a literal stay decided; a product of two variables does not, and takes a proof or `mul_u64_checked`, as in Verus, which turns nonlinear arithmetic off by default. The library part is not written yet.

### 2.13 Tuple types

**Tuple types replace the pair types of the library.** `Pair`, `Sigma`, `Exists`, `Refined` and `Pack` were one idea, fields where a later one may depend on an earlier one, written five times with predicates encoded as lambdas. Signatures are what a person reads, and they were the ugliest part.

**A tuple type is a list of binders in parentheses, with no keyword.** `(x: u64, y: u64)` already reads as a type: a parameter list is a telescope. The word `tuple` did two jobs. It told the type from the value, because `x: u64` was also how an argument went by name, and it carried the self name. `=` now says "this name gets this value", as in a binding and a loop state, and the parser tells the two by the token: `:` is followed by a type everywhere, `=` by a value or a pattern. A `type` with a field list was rejected for tuples because it reads as a nominal declaration, and tuples are structural.

**A field mentions an earlier field bare.** A self name was the only way to mention a field, because rebinding makes results reuse parameter names, and a bare field could hide a parameter in silence. The library was checked: of 21 tuple types with a self name, none mentions a field whose name is also a parameter in scope. The hazard is possible and never happened. A field is structural, so renaming one costs nothing, and that is the remedy. It is the same price a parameter or a constructor field already pays, and a tuple now has the one convention the rest of the language has.

**A tuple value and a tuple pattern follow the class of the tuple type.** A runtime tuple names its runtime fields, an erased one is positional, as every call does (2.3). A module is the case with every field named, in any order (2.9).

**`{ e }` groups, and a list of one entry is an error.** `(e)` was a third reading of `(` beside the tuple type and the tuple value. A block already groups, so the reading goes, and `(` opens a list and nothing else. Rust allows `(e)`, and also has `{ e }` with the same value; here one spelling is the rule. Rejected: `(e)` as grouping.

**No unnamed tuple fields, no `()` for `Unit`, no `in` clause on `match`.** Two spellings of one type; one more production for one line of prelude; indices are unified, and a stuck one is a hypothesis of the branch.

### 2.14 `loop`

**`loop` is a function called where it is written; the back edge is a call.** A loop must give, at the back edge, the new value of every state variable and the new proof of every fact about them. There is no SMT solver to find those proofs again, so they are passed by hand, and an argument list is where they go. It is also what the backend builds: a block with parameters. ATS has both forms and recommends this one.

**`self` is callable in tail position only, and that is checked.** Constant stack is what makes it a loop, so the reader must not have to check it. There are no implicit destructors, so nothing runs after the call and every syntactic tail call is a real one. A `function` may still recurse on the stack.

**An inner loop in tail position may jump to the outer one.** The tail positions of a loop that is the last statement of another loop's body are tail positions of that body, so a call to the outer label from there is a jump to its head. Both loops are join points in GHC's sense (Maurer, Downen, Ariola and Peyton Jones, *Compiling without continuations*, 2017), and a jump to an enclosing join point is allowed from one declared in its tail. Nothing is added to the core: two local functions that only tail-call each other are a cycle, and section 5 already compiles such a call as a jump. `break` and `continue` stay out: a labelled `continue` is that call, and a labelled `break` is a value in tail position.

**A `loop` has no result type; an invariant is a state.** `-> T` on a loop read as the type of the loop, and it was not: `T` could mention the states, and then it was the type of the loop's function at any turn, an invariant. The invariant is now written as what it is, a state of class `0` with no start value, which the checker proves at the entry and at every `self`. The power is the same: the old form owed a conversion of the result at every call, and this one owes the invariant. The result is the expected type, as for a `match`.

**The start value of a state sees the states before it.** A fuel over a state, `fuel = wf_nat(n = m)` with `m` mentioning `i`, needs it. A state's own name in its start value is still the outer one, so `vector` is still `vector = vector`.

**Loop state writes types only where they are the invariant.** Section 1.2: nothing is inferred, and the class comes from the type. The type of the first value is right whenever it mentions no other state variable. A wrong guess is a type error at the first call, never unsound.

**No `for` and no iterator protocol in the language.** `for x in v` calls a user's `next` that nobody wrote down, and finding that `next` is instance search. An iterator over a `Vec` is a resource, so every exit has to say where it goes, and then it is loop state. The bounds check that iterators remove in Rust is already gone here. A protocol can be a library convention used inside a `loop`.

**No loop call that names only what changed.** A second spelling of a call. Repetition costs a language model little and ambiguity costs it a lot. The erased states are found at every `self` and are never written.

### 2.15 Constants and keys

**`const` is a prefix of an expression, not a statement word.** One rule covers a binding, `x = const e`, an argument, `f(const e)`, a block, `const { ... }`, and a key at the head of a binder's type. Zig's `comptime` sits in the same two places, and Rust writes `const X` and `const N: usize` with one word. Rejected: `const` as a statement word, `const x = e`, a second spelling of `x = const e`; constants at the top level only, which works, since closed values do not depend on scope, and forbids a constant next to its one use.

**A value form needs no `const`, and a closed term is one that mentions no runtime variable.** A literal, a constructor of value forms, a lambda, the name of a function, a type and an `extern` value have nothing to compute, so `x = 4096` writes no word. An erased binder is not a runtime variable, so a record of lambdas over an erased `region` is closed. A binding is transparent, so a name bound to a closed term is closed.

**A closed computation without `const` is an error.** Folding every closed term silently would hide what the language wants visible: `seed = crc_step(crc = 255)` would be the checker's and `seed = crc_step(crc = input)` the machine's, and an edit from one to the other would change what runs with no error. With `const` written, the same edit is an error at the binding, "stuck at `input`". Running a closed computation as written puts `4000 + 96` in the binary as an `add` nobody asked for, and cannot be the rule at the top level, where nothing runs. Refusing it gives one rule for a body and for the top level, and forces the choice where there is one: `const`, an input, or the literal. A value form is never refused, since nothing in it computes. A call that reaches an extern with no equation, or a definition that may not end, is no closed computation: nothing could compute it, so it runs. Zig infers "comptime-known" from the initializer; that inference is the hidden cliff. Rejected: folding every closed term with no word; `!` on a call for "runs", which every runtime call and operator would carry; `'` on a name for "depends on a parameter", a mark per mention, or at the declaration a mark on the common case; `:=` for a runtime binding, which marks the birth only and cannot mark a parameter.

**`const` on what adds nothing is an error.** `const` inside `const`, on a value form, or on a term of class `0` says nothing, as a mark equal to the class says nothing (2.1): one spelling. A term of class `0` is the checker's by its class and never writes `const`.

**A large constant is read in place through `ref const`.** A `const` of class `*` is an immediate at each mention, and a table of many words would be copied at each one. The frozen reader (4.6) puts it in static data once.

**A key, `name: const T`, is the predicate of `const` read from the other side.** `const e` says that what I produce is closed; `n: const u64` says that what I receive is closed. The consequence, not a second meaning, is that the body may treat `n` as known, match on it and use it as an immediate, and the only way to honor that is to compile the body once per value, which is what `T: Type` already does (section 5). Rust's const generics and Zig's `comptime` parameters are this. At the call a key is written as an erased binder is, left out and found or `name = e`, and nothing is passed. A term that mentions a runtime variable of the caller is an error at the call, where the mistake is. A key of class `1` is a fresh value at each mention, as any `1` constant is. Rejected: a key inferred from the body, since a body change would then break callers whose signature is the same; a key read off the signature by a rule, "a `0` binder a type of the signature is stuck on", which is implicit where the word costs nothing.

**No top-level value of class `1`, and a mention of a top-level value is its value.** A top-level name is unrestricted, so a `1` value there would be a fresh resource at each mention (2.2). Every other top-level value is a value form or a `const`, so a mention is an immediate and never a call (section 5).

**What the checker evaluates is read off signatures, and the externs of `machine.lus` reduce on literals.** What the checker can evaluate has to be a property of signatures: a closed call is a constant only if the callee's body reduces, and two things stop a body, an extern with no rule and a definition that may not end. The machine externs have equations, and the checker reduces them on literals as it reduces `nat(literal)`. Go and Ada compute constant arithmetic exactly at compile time and refuse overflow; here overflow is a decided obligation, as it already was. `add_u64_checked` carries its refutation in `.None`, so the checker needs no rule of its own for it. An extern with no equation never reduces, closed or not, so a closed call of it runs and a `const` of it is stuck. `alloc`, and every function that takes a `mut` or a `Ptr`, is stuck under `const`: no closed term holds a cell. Rejected: an extern over plain data refused without an equation, "give it a `Host`", which puts a false capability on a pure C function.

**`0` does not change.** In a type or a proof every variable counts 0, and `const` is not looked at there. A runtime mention of a `const` value is not a runtime use of a ghost, so it does not make a definition erased.

**Precedents.** Rust's `const` is inlined wherever it is used and has no address; `static` is the other thing, a symbol with one address. Zig has a comptime-known `const`, `comptime` on an expression and on a parameter, and no code before `main`. C 6.6 and C23 `constexpr` evaluate a constant expression during translation. Go's untyped constants have arbitrary precision and overflow is a compile error. Ada's static expressions are "evaluated at compile time, exactly". In Lean a definition is a definition, and the kernel reduces it.

## 3. Proofs

**Lemmas are proved, not assumed.** An unproved lemma is a declaration in disguise.

**A hole of a function type to a proposition is decided under its parameters.** The `trans` and `total` of an `Ord` instance are facts about every argument. Writing a lambda around `_` says nothing the type does not say already, and the parameters are hypotheses like the variables in scope, which the decision already reads.

**`Empty` is a goal form, and its certificate refutes the hypotheses alone.** An impossible branch closes with `absurd()`, a hole in an argument position that 3.1 decides like any other. The goal has no atoms, so every hypothesis is set aside and the certificate is a refutation of them. Rejected: `match _ { }` for an impossible branch, which needed a rule of its own for the scrutinee of a `match` with no branches.

### 3.1 Decided arithmetic

**The checker decides linear arithmetic; nothing else is automated.** Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It lives in the erased layer, so it hides nothing that runs.

**The arithmetic procedure emits a certificate, and a small checker verifies it.** A unary derivation about `2^64` cannot be written down, and that was the reason to trust the whole procedure. A certificate needs no such derivation: it is sums, divisions and case splits over big integers. The complete search is thousands of lines and the certificate checker is a page, so the trusted part shrinks by that much. Rocq's `lia` is built the same way.

**A decided proof is written `_`; the keyword `arith` is gone.** `_` already meant "the checker finds it", and operators already asked for these proofs without a word. One spelling also covers a later procedure for `List`. In a runtime position a hole is an error (2.3), so no value that runs is ever guessed.

**A fact matched by `_` stays a hypothesis.** The rule that it did not was a consequence and not a decision: `_` binds no name, so there was no variable to be in scope. What it bought was small. Anonymous facts already fed the arithmetic, the equations an operator leaves behind, and there is no reason for the fact of a test, `.Yes(_) = i < n`, to count for less than the fact of a `+`. The rule was a trap: `.Yes(_)` is what one writes for "I will not use this", and the checker was going to use it. An erased field a pattern leaves out is the same case. Rejected: keeping the rule as the one knob on the cost of the procedure; the knob is a lemma, as for any slow goal.

**The index equation and the `Eq` of a branch are hypotheses.** They are facts of the branch like any other, and 3.1 is what refutes an impossible one.

**`nat_inj` is assumed, and `Not(Eq(u64, a, b))` is read as numbers.** It is true of the machine and cannot be proved, since `u64` and `nat` are extern. Without it the `.No` branch of `==` tells the arithmetic nothing.

**A `decided` term is equal to any other with the same goal.** The procedure can find different certificates for one goal, and a term that depended on which would make two reads of one index differ by luck. These goals are facts about numbers with nothing to tell their proofs apart, so nothing is lost. It is not a `Prop` universe: a proof written by hand is still compared as a term.

**The cost of `sub` is stated, and there is no limit on it.** A limit on case splits would be a third outcome next to the proof and the counterexample, and 3.1 promises two. Lazy splits and setting aside unrelated hypotheses keep every library goal small. A goal that is slow has many truncated subtractions in it, and the repair is visible: fewer hypotheses in scope, or a lemma.

**A step of the content of an array carries the fact it decided.** `cell_at(items, i)` reduces to `nth(items, i, in_bounds)`, and `nth` takes the proof that `i` is in range, so the step that decided `Lt(i, length(items))` hands that proof on. `take` and `drop` have steps too, because `split` and `resize` state contents with them.

### 3.2 Decided equality

**Equalities are decided by congruence closure and emit a term.** The chains of `trans`, `sym` and `cong` were the longest proofs in `vec.lus`, and language models do worst where every step is an explicit proof term: on the same tasks, 27% in Lean, 44% in Verus and 82% in Dafny (Bursuc et al., 2025). Verus has a solver and sits in the middle, so automation is not the whole story, but the routine steps are where it helps. Congruence closure is decidable and complete for ground equations, and its output is checked by the core. A normalizer with built-in `List` rules was considered: the rule set is a choice that can be wrong, and the closure needs none.

**Congruence only at positions that nothing depends on.** `cong` cannot be stated for a position that a later type mentions without an equality between values of two types, and that brings a second equality, its lemmas and uniqueness of identity proofs into the core. Lean pays that price. Here the dependent positions are the indices of `nth` and its kin, and a lemma for each was already the rule (`nth_same`).

**One normalization step for the content of an array, as an exception to "no rule about `List`".** `cell_at(update(c, i, v), j)` is McCarthy's read-over-write, the theory every verifier decides by a case on `i = j`. The lists are `Cell` lists, which are the checker's, and the step asks 3.1, as the closure already does for `Nat` arguments. Without it every store would need one lemma instance per earlier store. The step decides the state, "may I read", and leaves the value, "what do I read", as a stuck term when the index is not decided, so `parent[x] = parent[parent[x]]` and a swap need no `match i == j`. Each step is a lemma of the prelude, so the trusted base gains only the length of an array. A split on an index that neither 3.1 decision reaches doubles the work, and more than eight in one content is refused as a limit of the compiler (LUS9006): it says nothing about the program, and a lemma or a test is the repair. The limit is on contents alone and is not a third outcome of 3.1, whose goals still end in a proof or a counterexample.

### 3.3 No size

**`NoSize` is a judgment the checker decides, not a keyword on the type.** ATS has `dataview` and Verus has `tracked`. Here it is a proposition filled by a hole, like arithmetic: written where it is demanded, so the error is there, and no new construct. The rule that constructors must not unify is what tells `Dec`, which needs its tag, from a proof with two shapes, which does not.

**Class and size are two things.** `Heap` is `1` and has no size; `u64` is `*` and has one. The class counts uses; the size is layout, and a declared type gets its layout from the backend's table or has none.

**A hypothesis about a family of types counts for each of its instances, found by first-order matching.** A generic declaration over a family cannot name the one type its content has, only every instance at once. Matching with the parameters of the hypothesis as the only unknowns is decided and never solves a name of the program; unification would, and "does this hypothesis cover this type" must not.

**`Self` is the former at the same type parameters.** Reading every application of the former as `Self` made `Box(Box(u64))` sizeless while `Box(u64)` had one word: the inner box is an argument, not the type being defined, and its `u64` is there at runtime. Value parameters and indices are left free: `Holds(id, next, tail)` inside `.Cons` has another `head` at every node, and comparing it would make the walk never end; a size cannot depend on an erased value, so only a `Type` or a family can change it.

**A parameter that the matching does not bind leaves the hypothesis out.** `function (absurd: Empty) -> NoSize(u64)` can always be written and can never be applied, so counting it would make `u64` sizeless. Whether a parameter can be supplied is a question about inhabitants that the size judgment does not ask; leaving the hypothesis out loses a proof at most and never makes one up.

### 3.4 Equal types

**A mismatch between equal types is closed by the checker.** It only acts where there was an error, only with decided procedures, and only on erased arguments, so nothing that runs is affected and failure is the old error plus the equation. It removes the casts whose target type is already written.

**An inserted cast goes one position at a time, and stops where a family is not a type.** Finding which occurrences to abstract is higher-order and has no best answer. One position at a time has one answer. Every cast that the library lets the checker insert has this shape.

**`Ptr` and `[T; n]` are injective.** Unification takes them apart like any former. An identity between two formers, `[T; 1]` and `T`, would give it two solutions (2.10).

## 4. Resources

### 4.1 Private constructors

**A resource is a type of class `1`, and a private constructor is what keeps it one.** The class says a value is used exactly once. Who may build one and take it apart is the module's choice: `1 type Fd { Fd(raw: u64) }` with a public constructor could be made from any `u64`. So a resource is `1` by its type, and its constructor stays in its module.

**A `*` mark on a type with a `1` field is an error at the declaration.** With the class on binders the mistake was not unsound, and showed only at the construction site, far from its cause. With the class on the type the mismatch is visible at the declaration, and the error is there.

### 4.2 Tokens and capabilities

**`Host` is the root capability, and every other capability opens from it.** An extern that takes a capability never reduces, and a signature that takes none is one the checker may evaluate: the token marks what touches the world. What it no longer does is carry state from line to line. `puts(ref host, "a"); puts(ref host, "b");` are ordered by the block (2.7), so the capability is lent and gives nothing back. The hole the token closed, a resource from nothing, is closed by classes now: a `Vec` is `1` by its type, so `v = new(cap)` used twice fails with or without a token, and the argument that tokens stop an inference of `*` is gone with inference.

**The name `Host`.** `World` is Clean's uniqueness world and GHC's `State# RealWorld`. To a reader who does not come from there, `function (world: ref World)` reads as a game, and "a heap opened from the world" explains nothing. The thing is the environment that hosts the program and gives it memory, I/O, threads, time and the way out. `Host` is the word WebAssembly and bare-metal targets use for exactly that, and it reads in every use: `puts(ref host, text)`, `open_heap(ref host)`, `exit(ref host, 1)`. Rejected: `World`. `Io`, after Zig, where an `Io` value goes to every function that does I/O: it names one branch, and under it `open_heap(ref io)` reads as memory from I/O, so memory had to become a sibling of the root in `main`, which then grows with every capability. `Os`, false on a target with no system; `Env`, which means the environment variables; `System` and `Process`, which read worse in a call.

**One root, and branches.** Memory comes from the environment as much as I/O does: `mmap` on a hosted target, a region on bare metal. A branch is what a library takes when it wants to say less than "I do anything": `vec.lus` takes a `state: mut A.State` and never the root, so a data structure is pure to every reasoning that is not about memory. Whether a signature names its effect, a console or a clock, is the same choice, and the library makes it per capability. Zig puts everything on `Io`; Austral opens `FileSystem` and `Network` from a root capability. Both shapes are this one.

**`Heap` is the state of the `malloc` allocator.** Allocation lends it, so a data-structure library depends on `Heap` and not on effects. Another allocator's state opens from what it is built on.

**Nothing drops an owned value, so nothing leaks.** An allocation hands out a `Ptr`, and only a `free` takes it back (2.10). A `main` that returns has freed every cell it allocated. The two ways around that are visible in the source: an `unbounded` loop that never leaves, and `abort`.

**The allocator's identity is in the type of a `Ptr`.** Rust's `Box<T, A>` checks that a box is freed by the allocator that made it; Zig passes the allocator at runtime, and "freed with the wrong allocator" is a class of bug. With the identity in the type it is a type error, across the FFI too: a `Ptr(T, heap)` handed to a C function declared over `Ptr(T, libc)` does not type. The cost is that every structure holding a `Ptr` carries the identity as an erased index, and the default `heap` keeps `Ptr(T)` the common spelling.

**C's memory is identities, not allocators.** `libc`, whose `free` is C's `free`, and `static` and `stack` are identities. Nothing allocates in `libc` from the language, so an `alloc` for it would always say `.None`, and that is a lie. Rejected: `libc` and `files` as instances of `Allocator`.

**`alloca` is one extern, and `stack` is not an allocator.** A local `[T; n]` needs `n` known, because the frame does. An array whose length arrives at runtime, on the stack, is C99's variable-length array, and it is the one place a cell dies without a call: at the `}` of the block that made it, where the frame is restored. It is not freed and cannot fail, so as an instance of `Allocator` it would lie about `free` and `.None`. Rust never had a stable dynamic `alloca` and Linux removed every VLA, for stack overflow without warning; the language promises no stack bound outside recursion anyway, so the feature is coherent. A `Ptr(T, stack)` is never a loop state, where the frame would grow on every turn, and never stored, returned or passed to a tail call, where it would outlive its frame; `alloca` inside a loop body is refused for the first reason. Rejected: `Stack` as an `Allocator`.

**`puts` has no result.** It reads the capability and the text, and the language has no `i32` yet to give C's result a type.

**A thread gets a `Host` of its own.** A thread body runs after the call that started it returned, and a reader made for a call ends when the call ends, so the body cannot hold the parent's `ref host`. The extern gives it a `Host` of the same type. What a thread may do is what `main` may. Each `Host` is one sequence, and between two there is no order until a `join`, a mutex or a channel gives one; Iris's `spawn` and `join` are this. Rejected: a smaller type for what a thread may do, which is a list of what it may not, and nobody has one.

**A runtime is a trait, and a task is a state and a step.** Zig's `Io`, Rust's executors and Embassy show that who runs tasks is a library choice: OS threads, an event loop over io_uring, an interrupt loop on a microcontroller. An event loop cannot run a function, because a function does not suspend, so the shape every runtime can run is a state `S`, a start, and a `step` from a state and an event to the next state or the result. It is Rust's `poll` written by hand, the sans-I/O protocol, the protothread. The frame is the `S` the writer wrote, its size is the size of `S`, it lives where the writer puts it, and it never moves while suspended, so nothing like `Pin` exists. What is given up is `await` inside a function; what is kept is that what is read is what runs. The instance is a key, so a task type is one per instance, and the trait needs no identity index. Rejected: `async`/`await` with a compiler transform (Rust, Kotlin, Swift: a hidden frame, `Pin`, cancellation by drop, allocation in the machinery); stackful coroutines and green threads (Go, OCaml 5, Zig's evented backend: a runtime, moving stacks, a stack switch per foreign call); an identity index on `Runtime`.

**What this design does not have.** Cancellation by drop, which gave Rust its cancel-safety bugs: a handle and an operation in flight are `1`, consumed by `join` or `cancel`. Safety that depends on a destructor running: there is no destructor. Hidden allocation in the machinery: `Waker`, `swift_task_alloc`, Kotlin's continuation, OCaml's fibers. Frames that grow without saying so: the frame is a type. A "must await" that is a convention: a `1` handle cannot be forgotten.

### 4.3 Copyable data

**A value is copyable when its type is `*`.** `Copy(T)` was a class of types threaded by hand: an extern type with no constructors, instantiated by the library, passed as an argument to every `read` and `get`, and `to_many` to turn an owned value copyable in generic code. With the class on the type, `T: * Type` says it once, and substitution says it for every instance.

### 4.4 Returning a token with a result

**A lent state gives nothing back, so a result is only what is new.** An allocator's state goes in as `mut` and is written in place, so `alloc` returns `Option((p: Ptr(X), empty: Eq(p.val, .Uninit)))` and nothing else. Threading the token through every result made most functions return a tuple that repeated their arguments.

**A fact rides next to its value in a tuple with a `0` field.** `(got: T, same: Eq(T, got, stored))` erases to the value, so the fact costs nothing, and the caller reads the equation where it reads the value. An owned result with a state that changes returns the state in the tuple: a `pop` that consumes the stack returns the rest.

### 4.5 Lambdas

**A lambda captures erased variables only, and what it needs at runtime is explicit state.** A function value is a code address, always, so a function type is `*`, the common case. A runtime capture was a struct passed by value that nothing in the text named: hidden state, with a type of its own that monomorphization copied a callee for, and a rule against building one at every turn of a recursion. What a lambda needs at runtime goes in as state, a record and a function that takes it, as `fold` and `unwrap_or_else` do, and the call says where it goes. A lambda captures no lend for the same reason. Rejected: `1` as the default class of a function type; runtime captures at all, and `1 function` for a lambda that owned one.

**No function that runs a lambda "maybe".** In Rust, `cached.unwrap_or_else(move || convert(buffer))` drops the closure on the `Some` path and a destructor frees `buffer`: a conditional call written nowhere. Here the state goes in and comes back on both paths, and a choice between two paths that consume the same resources is a `match` at the use site.

### 4.6 Lends

**Two words, `ref` to read and `mut` to write, at the call and on the type.** One `&` to read, with consume-and-return, `x = f(x)`, as the only way to change, covered every call from Luminus to Luminus, and section 5 made it free. It did not cover an `extern`. A C function that writes through a pointer and returns nothing, `void fill(size_t, uint64_t *, uint64_t)`, had no honest declaration: `(buf: Ptr) -> Ptr` claims a result C does not give, and `(buf: Ptr)` consumes the caller's buffer. What C has is a cell of the caller's, written by the callee and kept by the caller: `mut T`. Once it exists for `extern` it exists for every function, and then the call has to say which lend it makes, because `sum(&buf)` and `fill(&buf)` would read alike, which is the C++ reference problem: `f(x)` may or may not change `x`. Rust marks it `&mut x`, C# `ref x`, Hylo `&x`. Rejected: `&` on the name of a binder, `&heap: Heap`, since a reader stored in a record or sent to a thread had no type to be; a lent value written through an erased existential, a change nobody declared; one `&` to read with consume-and-return as the only write, which has no `extern` form; `&mut` as a type; `A -> B` and `&A -> B` as an in-out type with nothing at the call.

**`ref` and `mut` are forms of the language; `Ptr` is a former of the library.** A function receives a value, and `ref x` and `mut x` need the place of `x`, to make a word that points at it and leave `x` where it is. No function can do that with what it receives, so they are forms of the language, as `&x` is in C, Rust and Zig. Their types go with them: a pair stands on one side, as `&x : &T` does. `Ptr(T, id)` is a word that an allocator gave, and stays a former the checker knows, as `u64` is. Rejected: `Ref(T)` and `Mut(T, U)` as formers of the library beside `ref x` in the grammar, which read wrong; `ref` and `mut` as ordinary functions, which cannot take a place.

**No lend on a temporary.** A call, a literal or an operator has no owner after the call, and there is no destructor to end it. Rust allows it and drops the temporary at the end of the statement. Rejected: a lend on a temporary.

**`mut T -> U` says the type it leaves, and the result says the content.** A `Vec` that is set has another `items`; a buffer that is resized has another length. The caller has to know, and the callee's signature is where it learns it: this is `!T >> U` of ATS. A `[u64; n]` or a `Ptr` has no index to carry its content, and without a way to say what `fill` leaves, every C function that writes through a pointer would leave a buffer that can never be read again. So in the result type the name of a `mut` parameter is the exit content of its cell, which is ATS's dependent `U` with no new syntax. `T` and `U` have the same layout, because the cell is the caller's. Rejected, as ways to say "this parameter comes back": a list after the parameters, entries in the result, a body that gives them back without writing them, a call that rebinds its argument, an in-out mode. A lent cell never leaves its owner, so nothing comes back.

**`mut T -> U` only on a parameter.** The exit content of a `mut` is stated in the result of its function. A field, a binding or a result has no result of its own to state it in, so a lend there is `ref T` or `mut T` and leaves what it found.

**A lend is not counted.** A reader is mentioned at every read through it, re-lent, and dies unused when the owner is done; none of that is "exactly once", and the tables of 1.1 have no row for "dies". What protects the owner is the alive rule: while some variable whose type mentions the cell is alive, the cell is read-only or closed. So a `ref` is copied like a `*` value, which a comparator reading through `ref vector` inside a loop needs, and a `mut` is unique, which is what one writer means. Rejected: a lend of class `1`.

**"Alive" and not a count.** A reader count on the owner, as Bornat's permission accounting does, lets readers go back in any order, but it needed a spelling where a loop made a reader on every turn, and a rule for moving an owner with readers out. None of that is needed, because every `ref T` and `mut T` carries the identity of its cell as an erased index, and a type former that holds one carries it too. So the checker asks one question at every write, move and `free`: is some variable alive whose type mentions this cell? Rust's NLL is this question with regions in place of identities; the identities are exact here, so no region is inferred. Two limits follow from exactness and are accepted. A lend mentioned by a statement is alive in every branch of it, so `match c { .A { x = r[0] } .B { buf[0] = 1 } }` refuses the write that NLL accepts. And `r = match c { .A { ref x } .B { ref y } }` has two identities and no type, so a lend is never conditional. Rejected: a borrow checker with regions and lifetimes, and `&T` as a reference with a region; a reader count on the owner, spelled `out = k` or `out(x)`, and `&(n) X` as an owner spelled by its count; fractions, as a tree of halves with `halve` and `rejoin` and with a fixed denominator `2^64`, which are a count by another name and put an index on every memory type.

**A `type` with a lend field carries the cell it lends.** The alive rule reads types, so a value that stores a lend has to mention the cell in its type: `Cursor(view: ref [T; n])` has the identity as a hidden index, found by unification as `T` is found in `Vec(items)`.

**The owner does not move while a lend lives.** A local passed to `self` or moved into a record becomes another cell, and a `ref` of the old one would point at nothing. Rust refuses the same, E0505, and refuses it for a `Box` too, whose cell stays put, because a callee that received the `Box` could free it. So a `Ptr` with a `ref` alive on `p.val` is not passed either. Rejected: a `Ptr` that moves with readers out.

**A lend dies after the last statement that mentions it.** A lend that lives to the `}` blocks a write after its last use for no reason; Rust had that in 2015 and removed it with NLL. Here the last mention is not an analysis: scanning the rest of the block for the name is the whole computation. Rejected: a reader that ends at `}`.

**A returned lend comes from a function with exactly one lend parameter of its kind.** The caller has to know which of its cells the result lends. With one lend parameter of that kind it is that one, and the caller's content after the call is the result's.

**A lend of a local does not leave its frame.** A body-local is a new cell on every turn, so a lend of it stored in a loop state would lend last turn's cell; it is refused at the `self` that carries it. A tail call reuses the frame, so a lend of a local passed to one points into a frame that is gone.

**A lend given to a thread comes back in its result.** `Thread(T)` is all the parent sees of a body, so a lend that went into the body's state returns in `T`. The parent's `Thread(T)` then mentions the cell until `join` gives it back under a name.

**`ref const e` is the frozen reader.** `const e` is content the checker computes, and a reader of it that never dies is static data. `const` says how the content is known and `ref` says it is shared, so both are needed. It is `*` because no owner waits for it. A table of many words is read in place through it instead of being copied at each mention.

### 4.7 Traits and instances

**A trait is a record, an instance is a value of it, and the call says which.** `Copy(T)` was already this in its smallest form: a type with no operations, instantiated by the library, never searched. Coq, Agda and Lean define a class as a record and an instance as a value; what they add is the search, which the language leaves out for the reason `for` is left out (2.14): a function that nobody wrote down. What no search buys is real. There is no coherence rule and no orphan rule: two instances of `Ord(u64)` may coexist, and the call says which one runs. An instance lives where its writer wants. A trait's operations are reached through the value, so the question Rust answers with `<T as Trait>::f` does not arise. The price is one argument per constraint per call, written where it runs. The defaults make an instance short: `less` is solved from the type of `lt_u64`, and `trans` and `total` are holes decided under their parameters. Rejected: `T: Ord` as a spelling of `T: Type, ord: const Ord(T)`; instances found by a naming convention.

**The instance is a key, so a call through it is direct.** A field of function type is a code address, and a call through it is indirect unless the optimizer sees the target, which the language does not promise. Rust promises a direct call by monomorphizing on the `impl`. Here the parameter says it: `ord: const Ord(T)` is a key, closed at the call, the definition is compiled once per instance, and every `ord.lt` is `lt_u64`. Without `const`, `ord: Ord(T)` is a runtime record of addresses, which is what an instance chosen at runtime is; the signature says which. Rejected: the direct call as a rule on the argument, "a named definition gives the callee an instance of its own", which is decided at the call site and not in the signature.

**A relation field writes `-> 0 Type`.** A stuck application of a variable counts as `1` (1.1), so `less(a, b)` with `less: function (a: T, b: T) -> Type` would be an owned value, and `Ord`, `Sorted`, `Acc` and `Lex` would carry one. A relation is a proposition, and `-> 0 Type` says so.

**`A: 0 Allocator(id)` where the allocator is only named, `A: const Allocator(id)` where it is called.** `Allocator` is `*`, because its operations are functions, so `A: Allocator(id)` would be a runtime argument, a record of addresses passed at every call. `get` and `push` only mention `A` in types and need no value of it. `new`, `grow` and `free` call through it, and need the direct call and the layout of `A.State`, which only a key gives.

**The identity is an erased index of the trait.** `alloc` hands out a `Ptr` that only the same instance's `free` takes back, so the `Ptr` has to name the instance. A field's type cannot mention the record being built: a `type` is a telescope over its fields, and `self` names a function or a loop, not a value. So the trait is indexed by an erased identity, `Allocator(id: Region)`, its fields name `id`, and `Ptr(X, id)` carries it. `Region` is the one erased identity type; nobody constructs one, it comes fresh from an extern or as a declared constant, so two local allocators never unify. Rejected: allocators by region index alone, `Heap(region)`, which ties a cell to an allocator but not to its code, so a pool and `malloc` could not differ; `Ptr(X, self)` with the instance as its own index; the allocator as a runtime value, as Zig passes it, which lets a cell be freed by the wrong allocator.

**An arena is not an instance; it hands out lends.** An arena is a block asked for once and given back once, whose pieces are never freed one by one. Pieces as `Ptr`s would be `1` values with no consumer, and a `close` that ignored them would free under live pieces. So an arena's `alloc` returns a `mut` on a cell of its block, which dies at its last mention, and `close` is `free` of the block, which the alive rule refuses while a piece lives. An arena with a `free` that keeps returned pieces in a list is a real allocator, and pays at runtime for what an arena exists to avoid; `bumpalo` in Rust takes only types with no destructor, which is "only `*`" here. Rejected: an arena as an instance of `Allocator`; a copyable `Ptr` into an arena, since two copies write one cell and the content the checker keeps goes false.

**An instance is named `of_<type>`.** A name bound in a file hides the prelude's (2.9), so `pub u64: Ord(u64)` would hide the type `u64` inside its own signature. `ord.of_u64` reads as what it is.

**`malloc` is in `memory.lus`.** `Region`, `Allocator`, `Ptr` and `malloc` depend on each other in that order, and one file holds them.

## 5. Compilation

**A function value is a code address; a call through a key is direct.** The C trade: what you read is what runs, and the optimizer removes the indirection when it sees the target. A key gives the promise where the writer asks for it, because `const` already exists for constants and a key is the same predicate read from the other side. Placement rules in the style of Futhark were rejected as more language than the gain was worth.

**The backend's table only says which externs are instructions.** "One instruction" for `+` and "an extern becomes an external symbol" could not both hold. An instruction is something the backend knows how to emit, so that knowledge is its own. What produces nothing is a `0 function` and says so in its type. An extern outside the table is a C symbol.

**A declared type the backend does not know has no size, and a type with a size is defined.** A token and an opaque C type are the same thing: a type the checker knows nothing about and none of whose bytes the program handles. A C struct that crosses by value is a `type` with the same fields in the same order, because the layout is the C struct of the target. An opaque C type is held behind a `Ptr`, with the C side owning the memory. A `function` that returns an opaque type by value would be a false prototype, of the kind of declaring `puts` without `text`, and every `extern` is the trust boundary with its prototype part of what it asserts. The error that refused an unknown extern type caught one form of the false prototype and made every token need a second word.

**`Str` is the bytes of a string.** It has no size of its own, so it is held behind `ref` or `Ptr`: `ref Str` is `const char *`, `Ptr(Str, libc)` is what `strdup` returns and `free` takes back. Rejected: `Str` as the address, a `*` word, which cannot say who frees a string.

**The C prototype of a lend is a pointer.** A `ref T` is `const T *`, a `mut T` is `T *` and is not in the C result, a `Ptr(T, id)` is `T *`, and tokens, lends of tokens and erased binders are absent. So a C function that writes through a pointer has a true prototype.

**Every runtime binder has a layout that erased values cannot change.** Without it "inductives get a fixed layout" and "`cast` compiles to its argument" do not follow: a type computed by `match` on an erased `Nat` has two sizes.

**A tail call inside a recursion cycle is a jump.** The stack only grows without bound through recursion, and the cycles are known from `self`, labels and forward declarations. No keyword and no new error.

**An owned parameter that is returned is updated in place.** It keeps `x = f(x)` free for a record of any size, which is still the register form for a value of two words or less. A `mut` parameter is the same passing with no return. Ownership gives the exclusivity that `inout` needs in Swift and Hylo.

**A lend is one word.** `f(ref x)` and `f(mut x)` pass the address, which is what `f(x)` passes for an owned value of more than two words that comes back. A `*` value of any size is copied by `f(x)` and not by `f(ref x)`. A lend of a token is nothing. A local that is lent gets an address, as in C.

**Layout is the C struct of the target, padding included.** "Laid out as a C struct" already meant it. Said in full because `p.field` is an offset and an `extern` symbol reads the same bytes.

**`Option(Ptr(T, id))` is one word.** Rust promises the niche for `Box<T>` and `NonNull<T>`. A `Ptr` is never null: a null from `malloc` is `.None`, so the zero is free for `.None`. The niche is structural, on any variant whose one runtime leaf is a pointer, so `Option((p: Ptr(T), fact))` and `Option(ref T)` are one word too, and a linked list is `Option(Ptr(Self(id), id))` with no permission type beside it. A size-0 allocation calls `malloc(0)`, and a null is `.None`, so the promise holds there too.

**A top-level value is its value form, and a mention of it is an immediate.** A top-level `limit: u64 = 4096` became a function with no arguments, called at every mention, and `4000 + 96` ran inside it. The optimizer folded it and the language promised nothing. Now a top-level value is a value form or `const`, and code receives the value. Rust's `const` is inlined wherever it is used and has no address; C's `constexpr` and Zig's `const` are evaluated during translation.

**A definition is compiled once per value of its keys.** It is what `T: Type` already does, and the only way to honor that the body may treat a key as known, match on it and use it as an immediate. A `match` on a key compiles to the branch taken. Rust's const generics and Zig's `comptime` parameters are this. A key that takes many values is an input and costs code size, which the writer sees in the signature.

**A `Type` field forbids a layout only where a runtime field's type mentions it.** What the rule guards is that a layout never depends on an erased value; a `Type` field that no runtime field mentions changes nothing about the bytes, so `Tagged(T: Type, n: u64)` is one word. Reading the rule as "any `Type` field" would refuse it for no gain.

**A C symbol has one type, LUS6006.** The linker binds one name to one prototype; two prototypes for one name would be a call with the wrong arguments somewhere, which C leaves undefined. A generic `extern` called at two layouts is the same fact from inside the language. A `0 function` is not a symbol and is exempt.

**A binder of a family of types is monomorphized like a `Type` binder, and a type's variables are not part of an instance.** `cast` binds `value: Family(from)`: with `Family` left out of the instance the value has no layout, and `cast` could not compile to its argument. A family is erased, so keying on it costs nothing at runtime. A type argument such as `Vec(u64, items)` names `items`, an erased variable of the caller; the layout cannot depend on it, so folding every such variable into one placeholder gives one instance where a literal reading would give one per call site.

**A type that holds itself by value in a runtime field has no layout.** `List(T)` and `Nat` are the specification of a program, not its data: a linked structure at runtime holds the address of its next node, and a count is a `u64`. A layout for them would need a hidden pointer or a hidden allocation, which the language never makes. The checker still accepts a loop over a `List` state, and `lus build` refuses it with LUS6002: the split keeps the checker's rules about types and the backend's rules about memory apart.

**A type that holds itself at a larger type has no layout either.** `Nest(T)` holding `Nest(Pair(T))` has a finite value at each `T` and no finite layout for the family, and a layout is computed per type: the walk would build a struct for `Nest(Pair(Pair(..)))` without end. The test mirrors polymorphic recursion (LUS6004): the former met again at a `Type` argument that strictly contains the earlier one. A `Nat` index that grows and ends (`Down(k)` choosing `Unit` at `.Zero`) is finite and is not refused.

**Polymorphic recursion has its own code, LUS6004, found in two ways.** An instance larger at every position and strictly larger at one is the common case and is named exactly, with the two instances, so that the writer sees which call grows the type; `f(A, B)` calling `f(B, A)` is not larger and ends, so it is not refused. A growth that no pointwise test sees (`f(A, B)` calling `f(B, List(A))`) is caught by a bound on the depth of the chain of instances, which the error also names as this code: monomorphization is promised to end, and a bound is the only test that promises it for every shape. Keys are passed unchanged in a cycle for the same reason.

**`main` has one type, and a wrong one is LUS6005.** `function (host: ref Host)` is the whole contract with the host: every effect goes through the capability, and a `main` of another type would have to be given something the runtime does not have.

**A read through `Ptr(T, static)` is `volatile`.** Its content is never known because hardware changes it, so the compiler must not keep or drop a load or a store either.

**`[e; n]` is a loop of stores, and `[.Uninit; n]` is nothing.** An uninitialized content is a fact about the cells and costs no instruction. `resize` is `realloc`, and `free_libc` is C's `free`.

**A field path on a module reduces, and a `pub` alias is a symbol alias.** A module is a value the checker knows, so `vec.push` is `push` of `vec.lus` and the backend sees no module. A re-export emits an alias, no call.

## 6. System library

**`succ_u64` requires `succ(nat(x)) < 2^64`.** The earlier `nat(x) < 2^64` was always true and did not prevent overflow.

**Allocation returns an `Option`.** `malloc` can fail, so an extern that always returns a `Ptr` has a false type, and every guarantee rests on the externs being true. A primitive that reports failure also costs nothing over one that stops: stopping is `abort` in the `.None` branch, and the reverse cannot be written.

**`vec.free` takes an empty `Vec`, and `clear` empties one of copyable items by writing `len`.** Freeing a `Vec` that holds `1` items would drop them. A `*` item may be forgotten, so `clear` writes only the length, and the cells become spare room without a store each.

**Library names say what the thing is, in the words of C, Rust, Lean or Verus where they have one.** `Ptr`, `Cell`, `.Uninit`, `join`, `Region`, `Host`. `Cell` is Verus's `MemContents` and CompCert's `mem_contents`; `.Uninit` is C's and Rust's word; `join` is Pulse's, Steel's, Verus's and VeriFast's. The names of Lean, Coq, Agda and Rust stay as they are: `Eq`, `Refl`, `Acc`, `Dec`, `Option`, `Vec`.

**`files` and `fopen` are an example, not library.** `fclose` returns an `i32`, and `i32` does not exist yet.

## 8. Errors

**Errors are part of the reference.** The writer is a language model, and what it reads back decides whether it can fix its code (section 8).

**One error for each definition, stable codes, JSON by line.** A model repairs a root cause better than its echoes, and most errors after the first in a dependently typed definition are echoes. Retries help little after the first few (DafnyBench), so the first message has to be complete. A code that never changes lets a model, and a test, name an error without matching prose. A retired code is never used again, so an old message is never read with a new meaning.

**Three codes for "this only works erased".** A model has to tell "a ghost is used at runtime" (LUS4001 at class `0`) from "this lemma cannot run" (LUS4002) and from "this value is not there to look at" (LUS4003). The repairs differ: change the type, move the call into a type or a proof argument, or pass a runtime test.

**A message says what to write.** "Missing `cap = ...`", "`T` is erased; write it after `cap`", "write `.None`": each names the text that repairs the call. A type is printed as it is written, implicit arguments left out, and when the two sides of a mismatch would print the same, the first argument that differs is printed by name on both sides. Lean, Rocq and GHC do the same behind a global switch; here the by-name spelling is how an implicit is written, so no switch is needed. A missing branch prints the branch to write, as Zig and Rust print a witness.

**One code for the kernel.** A second checker runs over the core after the checker, and infers nothing: it takes the core and the checker's answers and says yes or no (`compiler.md` 1). When it says no to a definition the checker accepted, one of the two is wrong, and the program is not: no repair by the writer is right. So the refusal is one code of a phase of its own, and its message says it is a bug in the compiler. Rejected: reporting the kernel's refusal under the code of the pass that disagreed, which would send the writer to repair a program that has no error.

**The kernel runs only on a run with no other error.** A definition that mentions a failed declaration is still checked, against the type that declaration claims, so that the run reports more. That check reads a declaration the language refused as if it held: a `0 function` that hands over a `u64` keeps its type after its LUS6001, and a call to it is accepted against that type. The kernel has no notion of a failed declaration, and must not have one, since reading the declaration as written is exactly what it refuses. So on a run with an error it would refuse the callers of every failed declaration, one LUS7001 each, in a run that already has the one error the writer must repair. Rejected: giving the kernel only the definitions that mention no failed declaration, transitively. That needs a walk over the mentions, and what it buys is a report of a compiler bug in a run the writer has to repair first anyway.

**Codes that start with 9 are limits of the compiler.** A model that reads LUS2001 repairs its program. One that reads "too deep" or "not built yet" must not: nothing in the program is wrong, and a repair would make it worse. A family of its own says so in the first digit.

**The evaluation of a `const` has a limit.** Termination is proved, and a proof of termination says nothing of time: `const build(2^40)` ends in years. So the checker stops after a fixed number of steps and names the `const`, as a limit of the compiler, LUS9005. Zig cuts at a branch quota; Lean's kernel has no cut.
