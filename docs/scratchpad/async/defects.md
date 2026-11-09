# Three checker defects found by the system layer

Each program is checked with the library of the repository:

```
compiler/target/checked/lus check --root case=DIR --root std=std DIR/main.lus
```

Each program is put in `DIR/main.lus`.

## 1. An else branch that returns from `main` may not leave a static access

A let-else whose else branch ends `main` is refused. The access to the static cell is left there with the content `.Uninit`, and `main` may leave it (lang.md 4.2). The same access left at the last `}` of `main` is accepted. The else path seems to be counted outside `main`, perhaps as a lambda, which resets the allowance.

```lus
(Host, puts) = std.effects;
memory = std.memory;

pub Ticket = 1 type { pub Ticket(number: u64) };

pub kept = memory.static(value = .None, T = Option(Ticket));

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    empty = kept.deref;
    .None = empty else { .Some(value = .Ticket) { puts(text = "full"); } };
    mut kept.deref = .Some(value = .Ticket(number = 7));
    puts(text = "stored");
};
```

```
error[LUS4001]: usage of `name` does not match its type: `kept.deref.access` is a token that has no name, and it is used 0 times: a token is used once, by a call that finds it or in the result of the function
  --> main.lus:10:40
   |
10 |     .None = empty else { .Some(value = .Ticket) { puts(text = "full"); } };
   |                                        ^^^^^^^
   = path: kept.deref.access
   = mark: tracked
   = count: 0 times
note: used here
  --> main.lus:11:5
```

Because of this defect, a static `Option` cell cannot be emptied with a let-else. The static-cell fixtures use a cell of a plain `1 type` instead.

## 2. A cell in the other machine's branch of `match target` has no access

Two local cells given to an extern in the `.X86_64Linux` branch of `match target` are refused when the program is checked for `arm64-apple`. The same program checks for `x86_64-linux`. With one cell it checks for both. The access the error asks for is named `left'1`, a second `left` that the source does not bind.

The command adds `--target arm64-apple`.

```lus
(Event, Host) = std.effects;
(Ref, Access, Part) = std.memory;
(Target, target) = std.target;

Pair = type { Pair(a: i64, b: i64) };

extern fill: function (
    done: List(Event),
    host: Host(done),
    asked: Ref(Pair),
    asked_value: 0 Pair,
    part: Part,
    asked_read: Access(asked, asked_value, part),
    left: Ref(Pair),
    before: 0 Pair,
    left_access: Access(left, before),
) -> (host: Host(append(_, done)), asked_read, after: 0 Pair, left_access: Access(left, after), status: i32);

run = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), status: i32) {
    match target {
        .Arm64Apple { (status = 0) }
        .X86_64Linux {
            asked: Pair = .Pair(a = 1, b = 2);
            left: Pair = .Pair(a = 0, b = 0);
            (status) = fill(asked = asked.ref, left = left.ref);
            (status)
        }
    }
};

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    run();
};
```

```
error[LUS4018]: there is no access here: no `memory.Access(left'1.ref, _)` is in scope for `left_access`: `asked.access` went to `the binding of `asked`` at line 23, `asked.access` went to `placed` at line 24, `placed(asked.access).access` was used at line 24, `asked.access` went to `join_part` at line 25, `left.access` went to `the binding of `left`` at line 24, `left.access` went to `placed` at line 25, `placed(left.access).access` was used at line 25, `left.access` went to `join_part` at line 25
  --> main.lus:25:24
   |
25 |             (status) = fill(asked = asked.ref, left = left.ref);
   |                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

`system.lus` works around it: `sleep_to` holds the cells, and the branch calls it.

## 3. `puts` with its `host` given by name counts its `read` twice

`puts` called with `host = kid` and its result bound by a pattern that names only `host` is refused. The `read` it gives back is a token with no name, and the checker counts it more than once. The same `puts` in a function that takes the `Host` as its own checks.

```lus
(Event, Host, puts, fork_host, join_host) = std.effects;

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    (host = mine, child = kid) = fork_host();
    (host = grown) = puts(text = "child", host = kid);
    (host = back) = join_host(host = mine, child = grown);
    (host = back)
};
```

```
error[LUS4001]: usage of `name` does not match its type: `puts(text = "child", host = kid).read` is a token that has no name, and it is used more than once: a token is used once, by a call that finds it or in the result of the function
 --> main.lus:5:22
  |
5 |     (host = grown) = puts(text = "child", host = kid);
  |                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = path: puts(text = "child", host = kid).read
  = mark: tracked
  = count: more than once
note: first use
 --> main.lus:5:22
```


# Three checker defects found by the driver

The same command checks each program.

## 4. A whole cell read through a view is refused with an equation that holds

A cell of the some-type `TaskCell(F = echo)`, full, is read whole through an address viewed at its arguments. By the 2.10 rule on full cells it is taken at those arguments and taken back. The read is accepted, but the access it gives back does not meet `whole`: the hole asks `value` equal to `value`, and fails. One side is likely the content packed and the other the value.

```lus
(Ref, Access) = std.memory;
(TaskCell) = std.driver;
memory = std.memory;

echo = async function (n: u64) -> u64 { n };

Parent = type { Parent(count: u64, slot: TaskCell(F = echo)) };

whole_through_the_view = function (at: Ref(Parent), value: 0 TaskCell(F = echo), whole: Access(at.slot.ref, .Init(value)))
    -> (whole) {
    child: Ref(TaskCell(echo, value.args)) = at.slot.ref;
    (got = all) = memory.read(at = child);
};
```

```
error[LUS3002]: an equality hole fails: `whole` asks the cell to hold `value`, and `memory.read(at = child).access` says it holds `value`
  --> main.lus:10:16
   |
10 |     -> (whole) {
   |                ^
   = left: value
   = right: value
```

## 5. After the mend, a field whose type names the left-out arguments has no access

The fields of a task's cell are moved out through a view and mended into the empty cell of the some-type. A read through the view then finds an empty cell, as lang.md 2.10 says: `header` gives LUS2002. `result`, whose type `F.Output(args)` names the arguments the some-type leaves out, gives LUS4018 instead: the mend took its access and nothing views it again.

```lus
(Ref, Access) = std.memory;
(TaskCell) = std.driver;
memory = std.memory;

echo = async function (n: u64) -> u64 { n };

emptied = function (at: Ref(TaskCell(F = echo)), access: Access(at, .Uninit)) -> (access) { };

header_read = function (at: Ref(TaskCell(F = echo)), value: 0 TaskCell(F = echo), whole: Access(at, .Init(value)))
    -> (whole: Access(at, .Uninit)) {
    child: Ref(TaskCell(echo, value.args)) = at;
    memory.move_out(at = child.header.ref);
    memory.move_out(at = child.result.ref);
    memory.move_out(at = child.frame.state.ref);
    memory.move_out(at = child.frame.slots.ref);
    emptied(at);
    (got = h) = memory.read(at = child.header.ref);
};

result_read = function (at: Ref(TaskCell(F = echo)), value: 0 TaskCell(F = echo), whole: Access(at, .Init(value)))
    -> (whole: Access(at, .Uninit)) {
    child: Ref(TaskCell(echo, value.args)) = at;
    memory.move_out(at = child.header.ref);
    memory.move_out(at = child.result.ref);
    memory.move_out(at = child.frame.state.ref);
    memory.move_out(at = child.frame.slots.ref);
    emptied(at);
    (got = r) = memory.read(at = child.result.ref);
};
```

```
error[LUS2002]: cannot infer: cannot infer `full`; write `full = ...`
  --> main.lus:17:17
   |
17 |     (got = h) = memory.read(at = child.header.ref);

error[LUS4018]: there is no access here: no `memory.Access(at.result.ref, _, _)` is in scope for `access`: ... `memory.move_out(at = child.result.ref).access` went to `the mend by field` at line 27
  --> main.lus:28:17
   |
28 |     (got = r) = memory.read(at = child.result.ref);
```

## 6. An empty slot viewed through a local loses what `block_on` gives back

An empty slot of the some-type is bound to a local at the full type, `child: Ref(TaskCell(echo, 7)) = parent.slot.ref`, and given to `block_on` as `at = child`. The tokens `block_on` gives back are not found at `child.result.ref`. Named by hand, they are found, but the slot is never mended, and `free` of the record fails with LUS4018. With `at = parent.slot.ref` given directly the program checks and runs; the fixture `an_empty_cell_taken_at_its_full_type` does that.

```lus

(Event, Host, Exited, exit, puts, open_heap, close_heap) = std.effects;
(Ref, Access) = std.memory;
(ThreadId, Mask) = std.invariant;
(Machine, Request, Step, Wake, Frame, NoSlots, AfterOf, TaskCell) = std.driver;
(inline) = std.inline;
memory = std.memory;
driver = std.driver;

echo_output = function (args: 0 u64) -> Type { u64 };
echo_state = function (args: 0 u64) -> Type { u64 };
echo_awaiting = 0 function (args: 0 u64, state: 0 u64) -> Option(Request) { .None };
echo_slots = function (args: 0 u64) -> Type { NoSlots };
echo_access = function (args: 0 u64, at: Ref(NoSlots), state: 0 u64) -> tracked Type { Access(at, .Uninit) };

echo_start = function (args: u64, at: Ref(NoSlots), empty: Access(at, .Uninit))
    -> (state: u64, filled: Filled(state), fresh: Eq(echo_awaiting(args, state), .None), slots: Access(at, .Uninit)) {
    (state = args, fresh = .Refl, slots = empty)
};

echo_step = function (
    args: 0 u64,
    at: Ref(Frame(u64, NoSlots)),
    out: Ref(u64),
    state: 0 u64,
    own: (access: Access(at.state.ref, .Init(state)), filled: Filled(state), result: Access(out, .Uninit), slots: Access(at.slots.ref, .Uninit)),
    got: Wake(echo_awaiting(args, state)),
    thread: ThreadId,
    done: List(Event),
    host: Host(done),
    root: Mask(thread, .Top),
) -> Result(
    (
        host: Host(append(_, done)),
        next: Step,
        after: 0 u64,
        own: AfterOf(echo_state, echo_output, echo_awaiting, echo_slots, echo_access, args, at, out, next, after),
        root: Mask(thread, .Top),
    ),
    Exited,
) {
    (access = cell, filled = full, result = slot, slots = kids) = own;
    .Start = got else { .Replied(same = same) { match same { } } };
    (got = value) = memory.move_out(at = at.state.ref);
    mut out.deref = value;
    .Ok(value = (next = .Done, after = state))
};

echo: Machine = .Machine(start = echo_start, step = echo_step, Args = u64, Output = echo_output, State = echo_state, Awaiting = echo_awaiting, Slots = echo_slots, SlotAccess = echo_access);

Parent = type { Parent(count: u64, slot: TaskCell(F = echo)) };

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (at = parent)) = memory.alloc(T = Parent).made else {
        .None { .Error(reason = exit(status = 1)) }
    };
    mut parent.count = 1;
    // The empty slot, taken at the arguments 7.
    child: Ref(TaskCell(echo, 7)) = parent.slot.ref;
    .Some(value = (rt = here)) = driver.open(D = inline).made else { .None { .Error(reason = exit(status = 1)) } };
    .Ok(value = (rt = again)) = driver.block_on(fut = .Future(args = 7, same = .Refl), at = child, rt = here, D = inline) else {
        .Error(reason) { .Error(reason) }
    };
    driver.close(rt = again);
    (got = seven) = memory.move_out(at = child.result.ref);
    match seven == 7 {
        .Yes { puts(text = "the child ran in the slot at its arguments"); }
        .No { puts(text = "the child gave another result"); }
    };
    memory.free(at = parent);
    close_heap();
    .Ok(value = { })
};
```

```
error[LUS2002]: cannot infer: cannot infer `access`; write `access = ...`
  --> main.lus:66:21
   |
66 |     (got = seven) = memory.move_out(at = child.result.ref);
   = type: memory.Access(parent.slot.ref.result.ref, _)
```

A fourth, LUS9003 when the step of an async function asks a single slot empty at `Slot(F = F)`, does not reproduce at the merged shape: it came from the step passing the machine as a term it built badly. The step asks the whole record of slots empty, and asking one slot also checks.

## 7. A parameter of an async function named `at` is taken for the machine's own

Fixed: `name#start` and `name#Kids` bind the address of the record of
slots as `at#`, which no parameter can be named; `join_next` of
`group.lus` takes `at`.

An async function whose parameter is named `at` is refused, whatever the parameter's type. The parts of the machine bind `at` themselves (`start(args, at, empty)`, `Kids(args, at, state)`), and the parameter is read as theirs. Any other name checks. Found at `54e7be6`, before any change to `machine.rs`.

```lus
(Event, Host, Exited) = std.effects;
driver = std.driver;

waits = async function (at: u64) -> u64 {
    .Yield(result = slept) = driver.yield_now().await;
    at % 1000
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    .Ok(value = { })
};
```

```
error[LUS2001]: type mismatch: expected `memory.Ref(?3)`, found `u64`
 --> main.lus:4:9
  |
4 | waits = async function (at: u64) -> u64 {
  |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = difference: at = the scrutinee, expected = memory.Ref, found = Integer
```

With `at: Ref(Pair)` it reads `expected second#Kids(at, State(frame = Start(at = args#.at)))`, `found memory.Access(at, Uninit)`. The fix is a name no source can write for the part's own binder, as `args#` is.

# Two kernel refusals found by the groups

Each program is checked with the library of the repository:

```
compiler/target/debug/lus check --root std=std DIR/main.lus
```

## 80. A match on `rem(a, 2)` whose branches are holes is refused by the kernel

The checker accepts `and_bit`, and the kernel refuses it (LUS7001, "the type of this term is not the type its place asks for"). The `.Zero` case of `s` matches on `rem(a, 2)` and closes each branch with a hole; with the match replaced by one hole, `.Zero { _ }`, both accept it. The match refines the goal and not the hypothesis `unfold`, so the two sides may read the branch's goal at different types.

```lus
// Bit `s` of `x`.
bit_at = function (x: Nat, s: Nat) -> Nat {
    match s {
        .Zero { rem(x, 2) }
        .Succ(t) { self(half(x), t) }
    }
};

both = function (x: Nat, y: Nat) -> Nat {
    match x {
        .Zero { 0 }
        .Succ(_) { y }
    }
};

// One step of `bitwise(.And)`.
and_step = function (w1: Nat, a: Nat, b: Nat) -> Eq(
    bitwise(.And, .Succ(w1), a, b),
    add(both(rem(a, 2), rem(b, 2)), add(bitwise(.And, w1, half(a), half(b)), bitwise(.And, w1, half(a), half(b)))),
) {
    .Refl
};

and_bit = function (w: Nat, a: Nat, b: Nat, s: Nat, inside: Lt(s, w))
    -> Eq(bit_at(bitwise(.And, w, a, b), s), both(bit_at(a, s), bit_at(b, s))) {
    match w {
        .Zero { absurd() }
        .Succ(w1) {
            unfold = and_step(w1, a, b);
            small: Lt(both(rem(a, 2), rem(b, 2)), 2) = match rem(a, 2) {
                .Zero { _ }
                .Succ(_) { _ }
            };
            match s {
                .Zero {
                    match rem(a, 2) {
                        .Zero { _ }
                        .Succ(_) { _ }
                    }
                }
                .Succ(t) {
                    down: Eq(half(bitwise(.And, w, a, b)), bitwise(.And, w1, half(a), half(b))) = _;
                    trans(cong(function (x) { bit_at(x, t) }, down), self(w1, half(a), half(b), t, _))
                }
            }
        }
    }
};

main = function () -> u8 { 0 };```

```
error[LUS7001]: the kernel refuses a definition the checker accepted: the type of this term is not the type its place asks for
  --> main.lus:24:1
   |
24 | and_bit = function (w: Nat, a: Nat, b: Nat, s: Nat, inside: Lt(s, w))
```

## 81. `bitwise` at a closed width: the checker reduces it in a hole's goal, the kernel reads an atom

The prelude says `bitwise` is an atom to a hole. In the goal of a hole, the checker reads `bitwise(.And, 0, a, b)` as `0` and the kernel as an atom, so the certificate does not match (LUS7001). Writing the proof as a term, `le_zero(n = a)`, passes both.

```lus
and_le_zero = function (a: Nat, b: Nat) -> Le(bitwise(.And, 0, a, b), a) {
    _
};

main = function () -> u8 { 0 };
```

```
error[LUS7001]: the kernel refuses a definition the checker accepted: the kernel reads another problem for a decided hole than its certificate was found for
 --> main.lus:1:1
  = first difference: fact 0, read from the goal; the checker read 1 unknowns and the kernel 2
```

# More found by the groups

## 82. An indexed family whose `Self` leaves an implicit parameter out is refused by the kernel

The checker accepts `Cells`; the kernel refuses it (LUS7001, "the type of this term is not the type its place asks for"). `n` is implicit in `Self(at, .Nil)`, found from the type of `at`. Written out, `Self(at, .Nil, n = k)` and the same in the two other `Self`, both accept it.

```lus
(Ref, Access) = std.memory;
memory = std.memory;

// The cells from `base` on, one access for each item of the list.
Cells = tracked type (n: Nat, base: Ref(Array(u64, n)), l: List(u64)) {
    Empty(k: Nat, at: 0 Ref(Array(u64, k)), rest: Access(at, .Uninit)): Self(at, .Nil),
    More(
        k: Nat,
        at: 0 Ref(Array(u64, k)),
        x: u64,
        r: List(u64),
        cell: Access(memory.at_cell(at, 0), .Uninit),
        rest: Self(memory.at_offset(at, 1, count = sub(k, 1)), r),
    ): Self(at, .Cons(x, r)),
};

main = function () -> u8 { 0 };
```

## 19. A call that gives back what a `const` key names is refused by the kernel where its result is not used

The checker accepts `first`; the kernel refuses it (LUS7001, "a call that is no term stands where no code is"). `seat` takes `F: const Machine` and its result names `F`; a call of `memory.index` in its place passes both.

```lus
(Ref) = std.memory;
(Machine, TaskCell) = std.driver;
memory = std.memory;

Seats = type (F: Machine, n: Nat) { Seats(word: u64, seats: Array(TaskCell(F = F), n)) };

// The address of seat `s`.
seat = function (F: const Machine, n: Nat, at: Ref(Seats(F, n)), s: u64, inside: Lt(nat(s), n))
    -> (cell: Ref(TaskCell(F = F)), same: Eq(cell, memory.at_cell(at.seats.ref, nat(s)))) {
    memory.index(at = at.seats.ref, i = s)
};

first = function (F: const Machine, n: Nat, at: Ref(Seats(F, n)), s: u64, inside: Lt(nat(s), n)) -> u64 {
    (cell, same = e) = seat(at, s, F = F, n = n);
    s
};

main = function () -> u8 { 0 };
```

## 20. A `Capturable` parameter of an indexed tracked family, passed into a lambda family in a field, is refused by the kernel's positivity

In `std/driver.lus`, `Seats` had a parameter `capturable: Capturable(F.Args)` and its field `seat: SeatOf(...)` built `Promised(member_done(..., capturable), ...)`, where `member_done` is a lambda family. The checker accepts it; the kernel refuses (LUS7001, "a type is mentioned where it is not strictly positive", field 4). With the same proof carried in each list item instead of a parameter, both accept it.

## 21. A parameter named `at` of an async function meets the step's own `at`

Fixed with 7 of the first list: the parts bind `at#`; `join_next` takes `at`.

An async function with a parameter `at: Ref(GroupCell(F, n))` fails with LUS2001, "expected `spawn_in#Kids(at, State(...))`, found `memory.Access(at, Uninit)`": the step's binder `at`, the address of the slots, and the parameter share the name. Renamed `gc`, it passes.

## 22. The kernel read a type as code where a machine's arguments named another machine (fixed, 0e12d64a)

`block_on` of `outer`, whose argument is `Ref(TaskCell(echo, (x = 1)))`, was refused in `main` (LUS7001, "a call that is no term stands where no code is", at the definition). The checker writes `outer.State(args)` in the types of the cell `block_on` gives back. The kernel's `holds_action` took the field `State` off the record, a lambda over `outer#Args`, and read the lambda's binder type: the tuple type names `echo`, whose record holds its step, an action. A type is an erased position (rule 6 of lang.md 1.3), so `holds_action` now skips Pi and tuple types and the binder types of a lambda. Every program whose async function takes a group's cell hit it. Fixture: build/a_machine_named_in_the_type_of_another_ones_argument.

## 23. An async function with no `await` whose arguments hold a value of class `1` is refused

LUS2018, "`* type` needs every runtime field of class `*`, and a field makes this type of class `1`", at the function. The same body with one `driver.yield_now().await` before the close checks.

```lus
driver = std.driver;
(Descriptor, Open) = std.system;
system = std.system;

closes = async function (file: Descriptor, open: Open(file, .NonBlocking)) -> u64 {
    system.close_descriptor(file);
    0
};

main = function () -> u8 { 0 };
```

## 24. A member's arguments that hold a token do not survive the spawn's `await`

Fixed before this was looked at again, with
`a_group_handler_takes_the_open_of_its_connection_on_evented`: the echo
server in two seats, with its handler taking `file` and `open: Open(file,
.NonBlocking)` as two arguments in place of a `Socket`, checks at
`feat/channel` (fe783ecd) and builds and runs; so do a member whose token is
typed by a record value a call gave, and by the result of an awaited child.
Which earlier fix closed it was not looked for. Was open. Not the cause of 8: there the fact was dropped; here the state keeps a copy of the descriptor and the `Open` in the arguments names the binder, as in 15. Not reached by this round's programs, which spawn their long-lived tasks one by one, not in a group.

A server loop accepts a connection `(file = c, open = co)` and places `handle(file = c, open = co)` in a group. After `member_spawn(...).await`, `placed` gives `Group(gc, reseat(seated, nat(s), .Some(value = args)))`, and the loop's next state is refused (LUS2001): `expected Open(file, NonBlocking), found Open(f#11, NonBlocking)`. The state keeps a copy of `c` (`f#11`), and the `Open` in the arguments still names the binder. This looks like 15 above. Until it is fixed, a group cannot serve connections whose handler holds the connection's `Open`.

## 83. The way back from a cell laid over another's bytes misses the address law

A cell of `Ref(u64)` laid over the bytes of a `u64` cell, `value_at(raw = bytes_of(at = word))`, is given back empty as the `u64` cell. The checker makes the move lang.md 2.10 states for the way back: `as_bytes`, then the law `bytes_of_value_at`, then `as_uninit` at `bytes_of(word)`. That last move owes `Aligned(u64, bytes_of(word))`, and the hole fails. Its counterexample gives `bytes_of(value_at(raw = bytes_of(word)))` and `bytes_of(word)` two numbers, though the move it just made says the two addresses are one. The law moved the access and was not stated for the arithmetic. The same two moves written by hand check once `bytes.bytes_of_address` of both cells is in scope.

```lus
(Ref, Access) = std.memory;
bytes = std.bytes;

back = function (word: Ref(u64), view: Access(bytes.value_at(raw = bytes.bytes_of(at = word), T = Ref(u64)), .Uninit))
    -> (access: Access(word, .Uninit)) {
};
```

```
error[LUS3001]: an arithmetic hole fails: this hole has to prove `memory.Aligned(u64, bytes.bytes_of(at = word))`, and these numbers break it
 --> main.lus:5:40
  = counterexample: nat(memory.address(at = bytes.bytes_of(at = bytes.value_at(raw = bytes.bytes_of(at = word))))) = 8, nat(memory.address(at = bytes.value_at(raw = bytes.bytes_of(at = word)))) = 8, nat(memory.address(at = bytes.bytes_of(at = word))) = 1
```

The way there, from the access to `word` to the cell at `value_at(raw = bytes_of(at = word))`, is not made at all (LUS4018 at the write). lang.md 2.10 states it only from an access held at `raw`, so a program calls `bytes.as_bytes` first.

## 8. A spawned task whose arguments hold a token loses its cell's alignment across an `await`

Fixed in `3b293823`, with `a_task_that_holds_a_token_is_joined_after_another_await`. The stop chose the facts it keeps before it closed the kept set over the types of what it keeps, so a fact that named a value kept only erased, the `Listen` the spawn took, was dropped. The rule of lang.md 2.5 was right; the checker now closes the set first, then chooses the facts.

A parent spawns a child whose arguments hold a token, a `Listen`, then awaits anything else before the join. The join is refused: it owes `Aligned(TaskCell(holds, (ev, ear)), child)`, and the facts of `placed` the state kept do not give it. The same program with the `yield` taken out checks, and so does one whose child takes a `u64` where it takes the token, with a spawn between the spawn and the join. Where it holds, the fixtures spawn the task whose arguments hold a token last, with no `await` before its join.

```lus
(Event, Host, Exited, exit, open_heap, close_heap) = std.effects;
(Ref) = std.memory;
(TaskCell, Bell, Listen, make_bell, end_bell) = std.driver;
memory = std.memory;
driver = std.driver;

holds = async function (ev: Ref(Bell), listen: Listen(ev)) -> (value: u64, listen: Listen(ev)) {
    .Yield = driver.yield_now().await;
    (value = 1, listen = listen)
};

parent = async function () -> u64 {
    (heap = mine) = open_heap();
    (made = bell_made, state = after_bell) = memory.alloc(T = Bell, state = mine);
    .Some(value = (at = ev, access = bell_cell, alloc = bell_owned)) = bell_made else {
        .None {
            close_heap();
            0
        }
    };
    mut ev.deref = .Bell(state = 0, pad = 0, waiter = 0);
    (listen = ear, ring = bell) = make_bell(ev);
    (made = cell_made, state = after_cell) = memory.alloc(T = TaskCell(holds, (ev, listen = ear)), state = after_bell);
    .Some(value = (at = child, access = cell, alloc = owned)) = cell_made else {
        .None {
            end_bell(ev, listen = ear, ring = bell);
            memory.free(at = ev);
            close_heap();
            0
        }
    };
    (run, v = v, saw = seen, n = n, stake = whole, fact = sealed, words = words, ender = ender, waiter = waiter) =
        driver.prepare(fut = holds(ev, listen = ear), at = child, F = holds, args = (ev, listen = ear), cell = cell);
    .Spawn(key, held = promised) = driver.spawn(at = child, run, v = v, saw = seen, n = n, stake = whole, words = words, ender = ender, waiter = waiter).await;
    (task) = driver.spawned(at = child, key, held = promised);
    .Yield = driver.yield_now().await;
    .Join(result = joined, held = back) = driver.join(task, bound = driver.forever).await;
    driver.ended(at = child, held = back, joined = driver.surely(joined));
    (got = (value = one, listen = ear_back)) = memory.move_out(at = child.result.ref);
    (state = after_free) = memory.free(at = child, state = after_cell);
    end_bell(ev, listen = ear_back, ring = bell);
    memory.free(at = ev, state = after_free);
    close_heap();
    one
};
```

```
error[LUS3001]: an arithmetic hole fails: this hole has to prove `memory.Aligned(driver.TaskCell(holds, (ev, ear)), child)`, and these numbers break it
  --> main.lus:37:43
   = goal: memory.Aligned(driver.TaskCell(holds, (ev, ear)), child)
   = counterexample: nat(memory.address(at = ev)) = 0, nat(memory.address(at = at#.state.ref)) = 8, nat(memory.address(at = out#)) = 8, nat(memory.address(at = child)) = 1
```

Before the merge of `async/evented` at `a2d7d21` a larger program of this shape gave LUS9003 ("an id that this store does not hold") beside it; with the compiler of that merge it gives only the LUS3001.

## 9. The kernel refuses a driver named through an alias

A program names its driver as a value of another module, `chosen = std.inline.inline;`, and gives it as `D = chosen`. The checker accepts it, and the kernel refuses `main` with LUS7001. The same program with `(inline) = std.inline;` and `D = inline` checks. lang.md 2.9 states the alias `max = std.ord.max;` as the same definition under a new name.

```lus
(Host, Exited, exit, open_heap, close_heap) = std.effects;
driver = std.driver;

chosen = std.inline.inline;

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = here)) = driver.open(D = chosen).made else { .None { .Error(reason = exit(status = 1)) } };
    driver.close(rt = here);
    close_heap();
    .Ok(value = { })
};
```

```
error[LUS7001]: the kernel refuses a definition the checker accepted: the table of what may not end is wrong for this definition
 --> main.lus:6:1
  = definition: case.main.main
  = entry: case.main.chosen
```

## 84. A fact `prepare` gives that the program leaves unnamed cannot be inferred

The tuple `driver.prepare` gives holds `fact`, the erased fact of the invariant of the task's tokens. A parent that spawns two tasks and binds every field of each tuple but `fact` is refused at the first spawn with LUS2002, "the checker cannot work out `?131`", of type `Invariant(first_n, At(Started(first), first_v), Atomic, level_of(one, (1)))`. Binding it, `fact = first_fact`, checks; the fixtures bind it. A fact left with no name is not used once, so the program owes nothing for it, and the message names no binder to write.

## 11. A type that holds itself on the `Give` of a `Trade` is accepted

Fixed. Positivity took every declared former to be positive in each argument of type `Type`. A `Trade` reads its `Give` as the left side of a wand, so a type that held itself there was a recursion through the left of a wand: no reading of it is a fixpoint the model reaches, and the checker accepted it. `Splits`, `Objective`, `Capturable` and `NoMask` read a property of their type, which does not grow with its reading, and were taken to be positive too. lang.md 2.4 now names those arguments, and `Self` there is LUS5004 in `lus_core` and in `lus_kernel`; every other argument of type `Type` of a declared former of the library stays positive. The case is `check/fail/self_in_the_give_of_a_trade`.

```lus
(Trade) = std.trade;

Bad = type { Bad(t: Trade(Self, Unit)) };
```

```
error[LUS5004]: a type mentions itself where it is not strictly positive
  = rule: in an argument of `f` that it does not read as a value of the type
  = function: Trade
```

# Three checker defects found keeping state in place

## 12. The cell of an `alloca` of one cell is not reached by `x[0].ref`

`alloca(count = 1)` gives the access to an array of one cell, `.Uninit`. A call that asks the access to that cell at the address `x[0].ref` is refused, though `as_cell` of `memory.lus` is a move the checker writes (lang.md 2.10, 4.6). Writing `memory.as_cell(at = x);` first, and the address as `memory.index(at = x, i = 0)`, checks.

```lus
(Ref, Access, alloca) = std.memory;

take = function (at: Ref(u64), cell: Access(at, .Uninit)) -> (cell: Access(at, .Uninit)) {
    (cell)
};

probe = function (n: u64) -> u64 {
    (kids, cells) = alloca(count = 1, T = u64);
    take(at = kids[0].ref);
    n
};
```

```
error[LUS4018]: there is no access here: no `memory.Access(kids[..].ref.cell, Uninit)` is in scope for `cell`
 --> main.lus:9:5
  |
9 |     take(at = kids[0].ref);
  = request: memory.Access(kids[..].ref.cell, Uninit)
```

## 13. A loop with a `Host` state at the end of an async body that holds an array loses the `Host`

The loop is the tail of the body, and an array local is in scope. Binding the loop's value first, `got = loop (...) { ... }; got`, checks. The same body with no array local checks as written.

```lus
(Event, Host) = std.effects;
driver = std.driver;

counts = async function (first: u64) -> u64 {
    mine: Array(u64, 4) = [1; 4];
    loop (left: u64 = first, last: u64 = 0, ran: List(Event) = .Nil, host: Host(append(ran, done))) {
        .Yes = 0 < left else {
            .No { last }
        };
        .Yield(result = yielded) = driver.yield_now().await;
        match yielded { .Ok { } .Error { } };
        self(left = left - 1, last = mine[1])
    }
};
```

```
error[LUS4018]: there is no access here: no `effects.Host(append(_, done))` is in scope for `host`: `host` was used at line 6
 --> main.lus:4:10
  = went: `host` was used at line 6
```

## 14. The core accepted two parts of a machine that the kernel refused

While the step learned to keep a local's cell in the frame, two parts the checker wrote were accepted by `lus_core` and refused by the kernel with LUS7001: `name#Kids` and then `name#Asks` of an async function that spawns into an `alloca` of one `TaskCell(child, (n))`. In both, a type named the parameter `n` by the state's field in one place and by the argument `args#.n` in another, with no equation between the two in scope. The kernel is right (lang.md 3.4): the two are different variables. The parts are now written with one name for each, so the shipped compiler does not reach it; the core's acceptance of such a term is the defect, and it shows when a part mixes the two names.

## Left on the driver

- `inline` performs `Notify` with no deadline: `wait_bell` waits until the bell rings, whatever the request's bound.
- The `Output` of a machine is a `Type`, so a task cannot hand tokens back in its result. A task that allocates the cell of a task it spawns opens a Heap of its own from its Host, and frees the cell before it ends.
- A task an async function spawns is typed by the `.Spawn` reply at the reply's own `Done`, which only the equation of the reply's index ties to the cell. A state keeps no such equation, so the body calls `driver.spawned(at, task)` to hold it at `Task(at)` before an `await`. Keeping the reply's index equation in the state would remove that call.

# Checker defects found by io.lus

The same command checks each program. Seven are fixed, each with a
program of `compiler/tests/build`; the rest are open.

## 85. An access to an erased array among the arguments of an async function runs the checker out of memory

Fixed in `54e7be65` (a length hole owed twice in the step), merged at
`0fecf2f1`: the program below checks in 1.6 s and 55 MB. `io.lus` takes
its buffer as `cells: 0 Array(u8, nat(size))` again. An async function whose arguments hold
`cells: 0 Array(u8, n)` and an `Access(buffer, cells)`, kept across one
sleep, takes 8 to 14 GB and is killed. It checks in 1.5 s where the
content is written out (`Access(buffer, [.Uninit, .Uninit, .Uninit, .Uninit])`),
where it is `items: List(u8)` with `long: Eq(length(items), nat(n))` (the
form `io.lus` takes), and where `cells` is kept with no access. `n`
known or not, `Filled(cells)` or not, `long` given or not, change
nothing. A sample under gdb: `call::left_out_lengths` ->
`memory::left_out_with_length` -> `Ctx::hole_for_left_out` ->
`decide_in_place` -> `holes::Decide::arithmetic_goal` ->
`decided_meta` -> `closing` -> `holes::unfolded` -> `quote::quote_kept`,
then thousands of frames of `quote_in`/`quote_terms` and later
`eval_at`/`eval_list`, under `check_constructor` in the step.

```lus
(Ref, Access) = std.memory;
(Bound) = std.driver;
driver = std.driver;

once = async function (buffer: Ref(Array(u8, 4)), cells: 0 Array(u8, 4), access: Access(buffer, cells), bound: Bound) -> (access: Access(buffer, cells), ok: u8) {
    .Sleep(result = slept) = driver.sleep_until(until = bound.until).await;
    (ok = 1)
};

main = function () -> u8 { 0 };
```

## 86. A function whose result names an access in an equation is refused

Open. A builder of a read or a write request, as `driver.lus` writes one
for every other request, gives `(want, same: Eq(want, ...))`; where the
value names an `Access` parameter, the expected type names it `lent'1`.
An `Open` or a `Stake` in the same place checks. So `driver.lus` has
no `read` and no `write` builder, and `io.lus` builds both requests
where it awaits them.

```lus
(Ref, Access) = std.memory;

pub Hold = type { pub Hold(n: Nat, buffer: Ref(Array(u8, n)), before: 0 Array(u8, n), access: Access(buffer, before)) };

pub a = function (n: Nat, buffer: Ref(Array(u8, n)), before: 0 Array(u8, n), lent: Access(buffer, before))
    -> (want: Hold, same: Eq(want, .Hold(buffer, n = n, before = before, access = lent))) {
    (want = .Hold(buffer, n = n, before = before, access = lent), same = .Refl)
};

main = function () -> u8 { 0 };
```

```
error[LUS2001]: type mismatch: expected `Hold(buffer, access = lent'1)`, found `Hold(buffer, access = lent)`
 --> main.lus:7:13
  = difference: at = argument 3, expected = lent'1, found = lent
```

## 87. A request written where it is awaited kept the tokens it takes

Fixed in `ffedd05`, with `a_request_written_at_its_await_takes_its_token`.
A request that is a constructor or a local takes its tokens where
`perform#` stands, after the scope of the `await` is noted, so the state
kept them as tokens nothing used: after the stop `open` and
`reply#0.open` both answered (LUS4020). A builder call took them before
the note, which hid it.

## 10. A loop around an await could not hand a token on from turn to turn

Fixed in `8ecc9a4`, with `a_loop_hands_its_token_on_through_each_wait`.
Where a stop inside a loop resumes, the loop is written again with every
state starting from what the state kept. Four causes, one after the
other, on a loop whose turn gives its `Open` state to a request:

- the state kept the `Open` by name, since the next turn's body names it,
  though the request had taken it;
- a `self` that writes a token state got `from# = .None` after it, which
  the order of a call refuses (LUS2020, "`usable` is a token; write it
  after `from#`");
- with nothing kept, the loop had nothing to start the state from; a proof
  state whose type names a state before it started from a field typed by
  that state's field (LUS2001, `Eq(f#12, cast(value = f#12))`);
- the loop's states were typed by the kept copies of the parameters,
  matched to the arguments only inside the first turn (LUS2001,
  `Access(args#.buffer, args#.items)` against `Access(buffer, items)`).

## 88. A loop that writes a buffer at each turn

Fixed in `fa85585`, with `a_loop_writes_a_buffer_to_a_connection`. A
`self` in a branch of a `match` with no `await`, in a loop written
again, was copied with no `from#` (LUS2009, "`usable` is not a binder").
And `indices::recursive_ctor` evaluated every field type of a
constructor under its parameters alone, which the fields of `Reply`,
typed by the request their type is indexed by, do not allow (LUS9003, "a
core term that cannot be").

## 89. The length proof of a list given for an array names every local

Open. A request whose `cells` is a list given for an array,
`cells = contents(items)`, holds a `Sized` whose proof is a decided hole
applied to the whole scope of its site. The state keeps an erased copy of
what the request names, through that proof too, and asks a name for each:
a parameter a loop's capture hides, an unnamed local, or what the driver
gives, `perform#` (LUS2044). `io.lus` builds the content in a plain
function, `cut_from`, whose result names nothing of the loop.

```lus
(Event, Host) = std.effects;
(Ref, Access) = std.memory;
(Bound, Free, Request) = std.driver;
(Descriptor, Waits, Open, Stopped) = std.system;

remaining = function (size: usize, count: usize, sent: usize, within: Le(nat(count), nat(size)), below: Le(nat(sent), nat(count)))
    -> (left: usize, same: Eq(nat(left), sub(nat(count), nat(sent))), fits: Le(nat(left), nat(size))) {
    left = count - sent;
    (left)
};

advance = function (count: usize, sent: usize, left: usize, written: usize, same: Eq(nat(left), sub(nat(count), nat(sent))), below: Le(nat(sent), nat(count)), wrote: Le(nat(written), nat(left)))
    -> (sent: usize, below: Le(nat(sent), nat(count))) {
    (sent = sent + written)
};

write_all = async function (
    file: Descriptor,
    waits: Waits,
    open: Open(file, waits),
    free: Free(waits),
    size: usize,
    buffer: Ref(Array(u8, nat(size))),
    items: List(u8),
    long: Eq(length(items), nat(size)),
    access: Access(buffer, items),
    count: usize,
    within: Le(nat(count), nat(size)),
    full: Filled(contents(items), T = Array(u8, nat(size))),
    bound: Bound,
) -> (sent: usize, below: Le(nat(sent), nat(count)), result: Result(Unit, Stopped), open: Open(file, waits), access: Access(buffer, items)) {
    cells: 0 Array(u8, nat(size)) = contents(items);
    loop (sent: usize = 0, below: Le(nat(sent), nat(count)), ran: List(Event) = .Nil, host: Host(append(ran, done)), usable: Open(file, waits), whole: Access(buffer, items)) unbounded {
        .No = sent == count else { .Yes { (sent, result = .Ok(value = .Unit), open = usable, access = whole) } };
        (left, same = counted, fits = fits) = remaining(size, count, sent, within = within, below = below);
        asked: Request = .Request(op = .Write(file, buffer, count = left, waits = waits, open = usable, free = free, n = nat(size), cells = cells, access = whole, within = fits, full = full), bound);
        reply = asked.await;
        .Write(result = went, open = back, access = given) = reply;
        .Ok(value = .Wrote(written, below = wrote)) = went else { .Error(reason) { (sent, result = .Error(reason), open = back, access = given) } };
        (sent = next, below = under) = advance(count, sent, left, written, same = counted, below = below, wrote = wrote);
        self(sent = next, below = under, usable = back, whole = given)
    }
};

main = function () -> u8 { 0 };
```

```
error[LUS2044]: what lives across an `await` cannot be kept: this request names a value with no name, which the state keeps a copy of: bind it to a name
  --> main.lus:37:17
```

## 90. The kernel refuses the first turn of a loop written again where it mixes a state with what the state kept

Fixed with 33: what `from#` hands the first turn is typed by the fields
the states start from; fixture
`build/a_resumed_turn_reads_a_fact_of_the_field_its_state_starts_from`.

Was open. In the first turn of a loop written again, the checker takes a
state and the field it starts from as one, by the equation `from#` hands
on (`.Refl = t#i` with `Eq(sent, f#11)`); the kernel does not refine
there, and refuses a kept fact typed by `f#11` given where the code reads
`sent` (LUS7001, at a `Le(nat(f#11), ...)` against `Le(nat(sent), ...)`).
The same shape with no buffer, a fact about `sent` used after the stop
with `sent` itself, checks. `io.lus` copies the state into a local
before the stop and names only the copy after it. Still refused after
`2d953093`. The copy is made by a call whose body computes: `place`
gives `left = size - got`. A helper that only gives its argument back
reduces, and the copy is then the state again.

```lus
(Event, Host) = std.effects;
(Ref, Access, at_offset) = std.memory;
memory = std.memory;
(Bound, Free) = std.driver;
driver = std.driver;
(Descriptor, Waits, Open, Stopped) = std.system;

// A range at one count is the range at a count equal to it.
recount = function (n: Nat, buffer: Ref(Array(u8, n)), from: Nat, s: Nat, t: Nat, same: Eq(s, t), piece: Ref(Array(u8, s)), at: Eq(piece, at_offset(buffer, from, count = s)))
    -> Eq(cast(value = piece, Family = function (c: Nat) -> Type { Ref(Array(u8, c)) }, eq = same), at_offset(buffer, from, count = t)) {
    match same {
        .Refl { at }
    }
};


cut_from = function (
    size: usize,
    buffer: Ref(Array(u8, nat(size))),
    items: List(u8),
    long: Eq(length(items), nat(size)),
    access: Access(buffer, items),
    from: usize,
    within: Le(nat(from), nat(size)),
) -> (
    piece: Ref(Array(u8, sub(nat(size), nat(from)))),
    on: Eq(piece, at_offset(buffer, nat(from), count = sub(nat(size), nat(from)))),
    cells: 0 Array(u8, sub(nat(size), nat(from))),
    is: Eq(cells, drop(nat(from), contents(items))),
    full: Filled(cells),
    front: Access(at_offset(buffer, 0, count = nat(from)), take(nat(from), contents(items))),
    lent: Access(piece, cells),
) {
    rest = size - from;
    (piece, same = sliced) = memory.slice(at = buffer, from, count = rest);
    counted: Eq(nat(rest), sub(nat(size), nat(from))) = _;
    at = cast(value = piece, Family = function (c: Nat) -> Type { Ref(Array(u8, c)) }, eq = counted);
    on = recount(buffer, nat(from), counted, sliced);
    (left = front, right = back) = memory.cut(at = buffer, k = nat(from), access = access);
    lent = cast(value = back, Family = function (a: Ref(Array(u8, sub(nat(size), nat(from))))) -> tracked Type { Access(a, drop(nat(from), contents(items))) }, eq = sym(on));
    (piece = at, on = on, cells = drop(nat(from), contents(items)), is = .Refl, front = front, lent = lent)
};

mend_from = function (
    size: usize,
    buffer: Ref(Array(u8, nat(size))),
    items: List(u8),
    long: Eq(length(items), nat(size)),
    from: usize,
    within: Le(nat(from), nat(size)),
    piece: Ref(Array(u8, sub(nat(size), nat(from)))),
    on: Eq(piece, at_offset(buffer, nat(from), count = sub(nat(size), nat(from)))),
    cells: 0 Array(u8, sub(nat(size), nat(from))),
    is: Eq(cells, drop(nat(from), contents(items))),
    front: Access(at_offset(buffer, 0, count = nat(from)), take(nat(from), contents(items))),
    lent: Access(piece, cells),
) -> (access: Access(buffer, items)) {
    .Refl = is;
    back = cast(value = lent, Family = function (a: Ref(Array(u8, sub(nat(size), nat(from))))) -> tracked Type { Access(a, drop(nat(from), contents(items))) }, eq = on);
    (access = mended) = memory.mend(at = buffer, k = nat(from), within = within, left = front, right = back);
    (access = cast(value = mended, Family = function (c: Array(u8, nat(size))) -> tracked Type { Access(buffer, c) }, eq = array_eq(append_take_drop(nat(from), items = contents(items)), n = nat(size))))
};

remaining = function (size: usize, count: usize, sent: usize, within: Le(nat(count), nat(size)), below: Le(nat(sent), nat(count)))
    -> (left: usize, ends: Le(add(nat(sent), nat(left)), nat(count)), fits: Le(nat(left), sub(nat(size), nat(sent))), inside: Le(nat(sent), nat(size))) {
    left = count - sent;
    (left)
};

advance = function (count: usize, sent: usize, left: usize, written: usize, ends: Le(add(nat(sent), nat(left)), nat(count)), wrote: Le(nat(written), nat(left)))
    -> (sent: usize, below: Le(nat(sent), nat(count))) {
    (sent = sent + written)
};

one = function (left: usize) -> (written: usize, wrote: Le(nat(written), nat(left))) { (written = 0) };

twice = async function (file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits), size: usize, buffer: Ref(Array(u8, nat(size))), items: List(u8), long: Eq(length(items), nat(size)), access: Access(buffer, items), count: usize, within: Le(nat(count), nat(size)), bound: Bound)
    -> (sent: usize, below: Le(nat(sent), nat(count)), result: Result(Unit, Stopped), open: Open(file, waits), access: Access(buffer, items)) {
    loop (sent: usize = 0, below: Le(nat(sent), nat(count)), ran: List(Event) = .Nil, host: Host(append(ran, done)), usable: Open(file, waits), whole: Access(buffer, items)) unbounded {
        .No = sent == count else { .Yes { (sent, result = .Ok(value = .Unit), open = usable, access = whole) } };
        (left, ends = ends, fits = fits, inside = inside) = remaining(size, count, sent, within = within, below = below);
        (piece, on = on, cells = cells, is = is, full = full, front = front, lent = lent) = cut_from(size, buffer, from = sent, items = items, long = long, access = whole, within = inside);
        .Ready(result = got, open = back) = driver.ready(file, interest = .Readable, bound, waits = waits, open = usable, free = free).await;
        (access = again) = mend_from(size, buffer, from = sent, piece, items = items, long = long, within = inside, on = on, cells = cells, is = is, front = front, lent = lent);
        .Ok = got else { .Error(reason) { (sent, result = .Error(reason), open = back, access = again) } };
        (written, wrote = wrote) = one(left);
        (sent = next, below = under) = advance(count, sent, left, written, ends = ends, wrote = wrote);
        self(sent = next, below = under, usable = back, whole = again)
    }
};

main = function () -> u8 { 0 };
```

```
error[LUS7001]: the kernel refuses a definition the checker accepted: the type of this term is not the type its place asks for
  --> main.lus:77:1
   = definition: main.twice#step
```

## 91. The checker panics on a fact about a loop state used after a stop

Open, and older than the fixes above: the binary of `5c87472` panics too.

```lus
(Event, Host) = std.effects;
(Bound, Free) = std.driver;
driver = std.driver;
(Descriptor, Waits, Open, Stopped) = std.system;

bounded = function (count: u64, sent: u64, below: Le(nat(sent), nat(count))) -> Le(nat(sent), nat(count)) { below };

look = function (count: u64, sent: u64, inside: Le(nat(sent), nat(count))) -> u64 { sent };

counts = async function (file: Descriptor, waits: Waits, free: Free(waits), count: u64, bound: Bound, open: Open(file, waits))
    -> (sent: u64, open: Open(file, waits)) {
    loop (sent: u64 = 0, below: Le(nat(sent), nat(count)), ran: List(Event) = .Nil, host: Host(append(ran, done)), usable: Open(file, waits)) unbounded {
        .No = sent == count else { .Yes { (sent, open = usable) } };
        inside = bounded(count, sent, below);
        next = sent + 1;
        .Ready(open = back) = driver.ready(file, interest = .Readable, bound, waits = waits, open = usable, free = free).await;
        seen = look(count, sent, inside = inside);
        self(sent = next, usable = back)
    }
};

main = function () -> u8 { 0 };
```

```
thread '<unnamed>' panicked at crates/lus_elab/src/hypotheses.rs:1053:5:
what was kept of a hypothesis is not what the scope holds
```

## 15. A child's result typed by its arguments loses them where the parent resumes

Fixed, with `a_child_gives_back_a_token_typed_by_its_arguments`: the state keeps `fg#k: Eq(fa#k, <arguments>)`, matched `.Refl` where the parent resumes, and `apart` is written at the cell of the access whose address is a field address, which the kernel reads its values off. Arguments that read a binding with no name, as `cells` left out does, or an alias of a value the lowering bound, `first = reply#0`, are read through it. Not covered: 38.

Was open, half done. A parent that awaits a child whose result holds
`access: Access(buffer, items)`, `buffer` and `items` among the child's
arguments, gets the access at `Access(ra#1.buffer, ra#1.items)` after the
stop; nothing ties `ra#1` to the values the parent passed, so the parent
cannot give it back at `Access(buffer, items)` (LUS2001, "expected
`Access(args#.buffer, args#.items)`, found `Access(ra#1.buffer, ra#1.items)`").
Left unnamed, the field is LUS4023 and LUS5003. The shape: `sends` awaits
`pushes(file = s, size, buffer, bound, items = items, long = long, open = linked)`,
where `pushes` is the loop of `a_loop_writes_a_buffer_to_a_connection`.

A fix was tried and not committed. The plain function hands `child#` the
child's arguments, so the step can read them. The state keeps erased what
they name, the tokens among them as a request's are, and keeps an
equation `fg#k: Eq(fa#k, <those arguments>)` beside `fa#k`. The resumed
branch matches `.Refl = fg#k`, which makes `ra#k` those arguments.
(`fg#k` has to be in `MachinePart::numbered`, or `Gen::sym` gives the
function's own name.) The checker then accepts a parent that consumes
the token the child gives back. The kernel refuses one that returns the
token in its own result, and the refusal comes from
`forms::field_type`. An equation per argument fails earlier: an argument
whose type names another (`free: Free(waits)`) is not at one type on
both sides. Leaving `fg#k` a hypothesis, with no match, is not enough: a
call that unifies, such as `close_descriptor(file, open = back)`, does
not read it.

```lus
(Event, Host) = std.effects;
(Descriptor, Open, Instant) = std.system;
driver = std.driver;

nap = async function (file: Descriptor, open: Open(file, .NonBlocking), until: Instant) -> (n: u8, open: Open(file, .NonBlocking)) {
    .Sleep(result = slept) = driver.sleep_until(until).await;
    (n = 1, open = open)
};

// Kernel refusal with the fix; LUS2001 at `ra#0.file` without it.
naps = async function (file: Descriptor, open: Open(file, .NonBlocking), until: Instant) -> (n: u8, open: Open(file, .NonBlocking)) {
    (n = k, open = back) = nap(file, until, open = open).await;
    (n = k, open = back)
};

main = function () -> u8 { 0 };
```

So a server written as one async function cannot await `read_line` and
then `write_all` on the same buffer. The echo program,
`an_echo_server_and_client_on_the_inline_driver`, runs each step as a
root task, whose cell is typed at the arguments the caller writes.

## 16. A loop cannot start after a stop with the Host as a state

Open, and maybe a rule to write rather than a defect. After an `await`,
the `Host` is at a trace no name reaches, so a loop written there cannot
type `host: Host(append(ran, done))` (LUS4018, "`host` went to ...") nor
`Host(append(ran, _))` (LUS2001, "expected `Nil`, found
`driver.connect(...).await._`"). Every loop that awaits starts where its
body starts; a loop after a connect is a child of its own. A spawn before
the loop does the same: the loop's exit is LUS4023, "this exit does not
leave `host` ... as the loop found it: `host` was used at line ..." (the
spawn), with `ran: List(Event) = _`.

## 17. Smaller ones

- A loop state named `got` takes the name of the first field of `from#`
  in the loop written again after a stop. `read_exact` names its state
  `have`.
- A fact that is a field of a call's result, `(at, since = since) =
  place(...)`, is a transparent binding, so the state does not keep it as
  a fact. The measure of a loop then cannot read it after the stop. Give
  it to a call there: `grown(..., since = since)`.
- The plain functions of three tasks run with `block_on`, each with
  its cell, in one `main` are deeper than the checker goes (LUS9002). The
  echo program has one function for each side.
- An async function whose one parameter is a token is LUS2020 at that
  parameter: "write `(start)`: one bare name is the field of its name".
  Its arguments are a one-field tuple.

- A local named `want` awaited, `want = ...; reply = want.await;`, is
  LUS2020 "write `want`: a bare name fills the binder of its name":
  `perform#` takes its request by the binder `want`.
- A `tracked` record among the arguments of an async function counts its
  token twice (LUS4001, "`_._.held.access` ... used more than once"):

```lus
(Ref, Access) = std.memory;
(Bound) = std.driver;
driver = std.driver;

pub Bytes = tracked type (n: Nat, at: Ref(Array(u8, n))) { pub Bytes(cells: 0 Array(u8, n), access: Access(at, cells), full: Filled(cells)) };

once = async function (n: Nat, buffer: Ref(Array(u8, n)), held: Bytes(buffer), bound: Bound) -> (held: Bytes(buffer), ok: u8) {
    .Sleep(result = slept) = driver.sleep_until(until = bound.until).await;
    (ok = 1)
};

main = function () -> u8 { 0 };

# A checker defect found by evented

## 92. A token from a reply, kept across a later `await`, loses its descriptor

The reply of a `.Connect` gives the socket's `Open` back, typed at the reply's erased `file`, which the reply's index ties to the request's. Used before the next `await`, it is found at the descriptor the program named. Kept across a later `await`, the state keeps the token at that erased field and not the equation, and a call that asks `Open(file, …)` after it fails. The same holds of `.Accept` and `.Ready`. A program keeps the equation itself: it binds the reply's `file = f` and `here: Eq(f, file) = .Refl;` after the first `await`, and writes `.Refl = here;` after the next.

```lus
(Event, Host, puts) = std.effects;
(Descriptor, Open, Endpoint) = std.system;
driver = std.driver;
system = std.system;

keep = function (done: List(Event), host: Host(done), file: Descriptor, open: Open(file, .NonBlocking))
    -> (host: Host(append(_, done)), open) { };

connects_then_keeps = async function (file: Descriptor, given: Open(file, .NonBlocking), to: Endpoint) -> u64 {
    .Connect(result = joined, open = back) = driver.connect(file, to, bound = driver.no_bound, open = given).await;
    .Ok = joined else {
        .Error {
            system.close_descriptor(file, open = back);
            0
        }
    };
    .Sleep(result = slept) = driver.sleep_until(until = 0).await;
    (open = kept) = keep(file, open = back);
    system.close_descriptor(file, open = kept);
    0
};
```

```
error[LUS2001]: type mismatch: expected `system.Open(args#.file, NonBlocking)`, found `system.Open(f#1, NonBlocking)`
  --> main.lus:18:39
   |
18 |     (open = kept) = keep(file, open = back);
   |                                       ^^^^
note: the equation section 3.4 could not prove: `Eq(f#1, args#.file)`
```

## 18. A child whose body has an `unbounded` loop cannot be awaited

Fixed, with 46 and 47: lang.md 2.8 now leaves out, where code has to end,
a field of a constructor declared of a function type that takes or gives a
value used once. The `start` and the `step` of a machine are such fields, so
a machine whose step may not end stands as `F: 0 Machine`.

Was open. `child#` takes the child's machine as `F: 0 Machine`, and the
machine of a function with an `unbounded` loop may not end. A record that
may not end stands in an erased position only as an argument of a type
former (lang.md 2.8), so every `await` of such a child is LUS5003. An
accept loop is such a child. `io.lus` gives its loops measures, so a
caller may await them. Holding `F` in the program needs an entry the
checker cannot write, and `const F` is a key in a function type
(LUS2018).

```lus
(Event, Host) = std.effects;
(Bound) = std.driver;
driver = std.driver;

spins = async function (turns: u64, bound: Bound) -> (left: u64) {
    loop (left: u64 = turns, ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        .Yes = 0 < left else { .No { (left) } };
        .Sleep(result = slept) = driver.sleep_until(until = bound.until).await;
        self(left = left - 1)
    }
};

parent = async function (bound: Bound) -> u64 {
    (left) = spins(turns = 2, bound).await;
    left
};

main = function () -> u8 { 0 };
```

## 93. A loop handed a token to a child it awaits

Fixed in `dc6bfaf0`, with `a_loop_hands_a_token_to_a_child_at_each_turn`.
A token the future took before the `await` was kept by the state, as a
token nothing used yet, and the loop written again where the step
resumed started from it: LUS4001, "`held` is used more than once".

## 94. A token state whose type names a state of class `0`

Fixed in `4881d0a4`, with `a_token_state_of_a_loop_is_at_an_erased_state`.
`8ecc9a4` carried every state of class `0` in `from#` as a proof, and
`held: Ticket(seen)` named a `seen: Nat` the loop written again no longer
had (LUS1004). A state the types of the states name stays a state.

## 95. An array local named in the arguments of a task cell loses the cell

Open. `TaskCell(io.write_all, (..., buffer = data.ref, cells = data))`
names the local array `data` where its content is meant. After
`block_on` and `move_out`, `memory.free(at = cell)` finds no
`Access(cell, Uninit)` (LUS4018, "`_'1.access` went to `block_on`"). An
erased local holding the content works:
`bytes: 0 Array(u8, 4) = [104, 105, 33, 10];` and `cells = bytes`.


## 96. A loop whose buffer's content is a state

Fixed in `2d953093`, with `a_loop_reads_into_a_buffer_at_each_new_content`.
A loop whose states are a buffer's content, `content: 0 Array(u8, n)`,
and its fullness, `full: Filled(content)`, reads into the buffer at each
turn. Where the loop is written again after the stop, `from#` came after
the erased state, which the order of a call refuses (LUS2020, "`content`
is erased; write it after `from#`"). The proof `full` was decided by a
hole at the type the loop declares, and said nothing of the content it
stood for (LUS4005 at the read). `from#` now carries the proof, and the
first turn binds it by its name.

## 97. Two type keys that name two large constants never compare

Fixed: each comparison of two keys has a work budget of its own
(`lower::types::MOST_WORK`), past which the two are two keys. The build test
`two_types_that_differ_in_a_long_computation_are_two_instances` holds it.

Was open. Met in `std/evented.lus`. The backend keys each type it lowers by
converting it against every key it holds (`TypeKeys::intern`). The result
type of `mark & in_ring` and that of `mark & on_group`, with
`in_ring = 2^63` and `on_group = 2^62`, differ only in the constant. The
conversion unfolds both globals and compares `pattern` of the two values,
and does not end: `lus build` ran over 30 minutes in `ends_wake`, deep in
`conv::Conversion::{attempt, values, spines, glued}` under
`Leaves::held_whole`. `TooDeep` never fires. The same happened between
`entry & 4294901760` and `entry & 65535`. Evented now keeps its flags
small (16, 32) and two words per descriptor. With one large constant,
`x & stop_bit` everywhere, the keys are equal at once.

## 98. A wrapping sum read by field in a constructor's field crashes

Open. `.Tasks(..., front = add_wrap(a = front, b = 1).sum % seat_room, ...)`
gives LUS9003, "the compiler found its own data wrong: an id that this
store does not hold", at the function. Binding it first works:
`(sum = after) = add_wrap(a = front, b = 1);` and `front = after % seat_room`.

## 25. The result of alloca refuses both of its spellings

Open. `(at = seats) = memory.alloca(count = seat_room, T = Seat(thread));`
gives LUS2020, "this tuple takes `at` by position: write the pattern
alone". `(seats) = memory.alloca(...)` then gives LUS2011, "this tuple
has no field `seats`: the closest is `at`". `(seats, blank) = ...`, both by
position, works. The function has a parameter named `at`.

## 26. `[.Uninit; n]` is refused as a local of a type of class `1`

Open. lang.md 2.11 says `[e; n]` takes an `e` of class `*`, or `.Uninit`.
`seats: Array(Seat(thread), 256) = [.Uninit; 256];` gives LUS2024,
"`.Uninit` is no constructor of `Seat(thread)`". `memory.alloca` then
`memory.spread` gives the same cells.

## 27. A call in tail place after a call that took the Host

Open. In a branch, `(tried) = retry(...)` takes `host`, and a call in tail
place, `resume(...)`, whose result is `Host(append(_, done))`, gives
LUS4018: "no `effects.Host(done)` is in scope for `host`: `host` went to
`retry`". Binding the result first and giving it back works:
`.Ok(value = (tasks = later, over, joiner)) = resume(...) else { ... };`.

## 28. A task cell's alignment is lost across an `await` where its type names a variable

Fixed with 8 (`3b293823`): the same order of the stop's passes. A parent whose child's cell is typed by a parameter, joined after another `await`, checks. The fixtures that carry the fact in a `Placed(at)` can drop it.

Was open. An async parent allocates a task cell with `memory.alloc(T =
TaskCell(serve, (until, late, place)))`, spawns into it and joins it after
an `await`. The join's hole `memory.Aligned(TaskCell(serve, (until, late,
place)), cell)` fails: LUS3001, with only `placed(cell0#)` and
`placed(slot0#)` left as hypotheses. With constant arguments, as in
`the_same_program_on_inline`, the fact survives. It happens with arguments
of the parent (`args#.x`), with its locals, and with a token among them.
`a_line_echoed_between_two_tasks_on_evented` and
`a_cancelled_read_gives_its_buffer_back_on_evented` carry the fact in a
tracked value, `Placed(at)`, made by a tracked function from the cell's
access before the spawn, and take it apart before the join.

## 29. A fact named before an `await` is named after it, and is not there

Open. `(aligned = a) = memory.placed(at = cell, access = empty);` before an
`await`, then a join after it whose hole needs `a`, gives LUS1004: "`a` is
not a name in scope, where: main". So does a fact parameter of the async
function, and `kept: Placed(cell) = .Placed(aligned = a)` taken apart after
the `await`. The value of a tracked function, `(kept = kept) =
place_of(...)`, works.

## 30. A token parameter is not a name in the type of another parameter

Open. `server_cell: Ref(TaskCell(serve, (until, late, listener, listening
= listening)))`, with `listening: Open(listener, .NonBlocking)` an earlier
parameter, gives LUS1004: "`listening` is not a name in scope". A record
that holds the descriptor and its token, passed as one value, can be named.

## 31. A `match` on a whole read reply at the end of an async function

Open. `reply = asked.await; match reply { .Read(...) { ... } .ReadStopped(...)
{ ... } }`, where each branch gives the function's tuple of a count and the
buffer's access, gives LUS4023 at the `await`: "`_.access`, a
`memory.Access(args#.buffer, _'1._.after)`, does not leave this branch".
`.ReadStopped(...) = reply else { .Read(...) { ... } };` then the tuple,
checks.

## 32. The end of an `alloca`'s scope does not gather `[.Uninit; n]`

Fixed: the end of a cell of an array whose cells are not of class `*`
asks `.Uninit`, and writes the `gather` the request asks there; the
step's end asks each cell of the frame `.Uninit` by `emptied`, in a
statement of its own; `a_child_runs_in_a_cell_of_its_parents_frame`
writes no `gather`.

Was open. `as_cell` on an `alloca` of one cell asks the element, and the checker
spreads the whole access `.Uninit` into `[.Uninit; 1]` to answer it (lang.md
4.6). After the cell is emptied and `as_array` gives the array back, its
content is `[.Uninit]`, and the end of the block, which asks `.Uninit`
(4.6, "The stack"), is LUS4006: the checker does not gather there. An
explicit `memory.gather(at = kids)` after `as_array` checks
(`a_child_runs_in_a_cell_of_its_parents_frame`). 2.10 reads `.Uninit` as
`[.Uninit; n]` where that is asked; the end of a cell should be answered by
the same moves, so the reverse is the checker's to write.

## 33. A member's token from a tracked call, typed by a loop state, is refused by the kernel

Fixed: the type of `from#`, a state of the loop written again, named the
loop state `item` beside the field `f#5`, typed by the field `f#1`, in
the member's arguments: well formed only at the start value, and the
kernel reads the states before a state as variables (lang.md 2.14).
What the first turn alone takes is now typed by the fields; fixture
`build/a_member_takes_a_token_a_tracked_call_typed_by_a_loop_state`.

Was open. The checker accepts the loop below and the kernel refuses `map#step`
(LUS7001, "the type of this term is not the type its place asks for"). It
checks with `t = .Ticket` built in the arguments, with a `Ticket` whose type
does not name `item`, or with the same placement written straight, with no
loop. It still fails with the ticket taken apart from an indexed loop state
instead of made by a call. An awaited child, with no group, that takes a
token from a tracked call checks, in a loop or not. Maybe the kernel's side
of 24.

```lus
(Event, Host) = std.effects;
(Ref, Alloc) = std.memory;
(GroupCell, Group) = std.driver;
memory = std.memory;
driver = std.driver;

Ticket = tracked type (k: Nat) { Ticket };

make = tracked function (i: Nat) -> (t: Ticket(i)) {
    (t = .Ticket)
};

hold = async function (x: u32, t: Ticket(nat(x))) -> (v: u32, t: Ticket(nat(x))) {
    .Yield(result = yielded) = driver.yield_now().await;
    (v = x, t = t)
};

Held = tracked type (gc: Ref(GroupCell(hold, 1))) {
    Held(seated: 0 List(Option(hold.Args)), group: Group(gc, seated)),
};

map = async function (gc: Ref(GroupCell(hold, 1)), opened: Group(gc, driver.empty_seats(1, A = hold.Args))) -> (n: u32, held: Held(gc)) {
    loop (
        item: u32 = 0,
        ran: List(Event) = .Nil,
        held: Held(gc) = .Held(group = opened),
        host: Host(append(ran, done)),
    ) unbounded {
        .Held(seated = seated, group = group) = held;
        .Yes(proof = fits) = item < 2 else { .No { (n = item, held = .Held(group = group)) } };
        (t = tk) = make(i = nat(item));
        (placed = got) = driver.place(at = gc, fut = hold(x = item, t = tk), F = hold, n = 1, group = group);
        .Ok(value = (s, cell = seat, run, step, at_seat = at_seat, ids = ids, kept = kept, sid = sid, first = first, begun = begun, seen = seen, nm = nm, stake = sealed, words = words, ender = ender, waiter = waiter, placing = placing)) = got else {
            .Error(reason = (fut = back, group = full)) {
                .Future(args = (t = tb)) = back;
                .Ticket = tb;
                self(item = item + 1, held = .Held(group = full))
            }
        };
        .Spawn(key, held = promised) = driver.member_spawn(cell = seat, run, step, F = hold, head = gc.head.ref, ids = ids, part = memory.part_half(kept), sid = sid, first = first, begun = begun, seen = seen, n = nm, stake = sealed, words = words, ender = ender, waiter = waiter).await;
        (group = again) = driver.placed(F = hold, head = gc.head.ref, s, n = 1, at = gc, is = .Refl, cell = seat, at_seat = at_seat, ids = ids, kept = kept, placing = placing, held = promised);
        self(item = item + 1, held = .Held(group = again))
    }
};

main = function () -> u8 { 0 };
```

## 34. A result token typed by a runtime field and an erased field of the same result

Looked at, still open. The two uses are in `scale#plain`'s end: the
result is bound whole, `result# = _'1._`, and after it the checker opens
`placed(_'1._.range)` for the facts of the address (`at_offset` at
`mul(4, nat(_'1._.j))`), which reads the token the binding moved. The
open is asked where the type of `result#` is checked; it would have to
come before the binding, or read the facts off `result#.range`.

Open. LUS4001 at the function: "`_._.range` is a token that has no name,
and it is used more than once". A result typed by the argument `k` and its
own erased `after` checks, and so does one typed by a runtime field alone,
`(j: u64, t: Ticket(nat(j)))`, or by an erased field alone, `(n: u8, w: 0
u64, access: Access(cell, w))`.

```lus
(Access) = std.memory;
memory = std.memory;
driver = std.driver;

data = memory.static(value = [1, 2, 3, 4, 5, 6, 7, 8], T = Array(u64, 8));

scale = async function (k: u64, cells: 0 Array(u64, 4), access: Access(memory.at_offset(data, mul(4, nat(k)), count = 4), cells))
    -> (j: u64, after: 0 Array(u64, 4), range: Access(memory.at_offset(data, mul(4, nat(j)), count = 4), after)) {
    .Yield(result = yielded) = driver.yield_now().await;
    (j = k, after = cells, range = access)
};

main = function () -> u8 { 0 };
```

## 35. Awaiting a child that places a member in a group

Looked at, still open: it is 18 by another road. `driver.place` may not
end: it calls `member_prepare`, whose run code drives the member through
`drive`, which may not end. So `spawn_one#plain`, its step and its
machine may not end, and `child#` takes the machine erased (LUS5003).

Open. LUS5003, "something that may not end is in an erased position", at
the `.await` in `parent`. The child has no loop, so it is not 18. Which
callee makes the child's machine one that may not end is not known.

```lus
(Event, Host) = std.effects;
(Ref) = std.memory;
(GroupCell, Group) = std.driver;
memory = std.memory;
driver = std.driver;

Ticket = tracked type { Ticket };

hold = async function (x: u64, t: Ticket) -> (v: u64, t: Ticket) {
    .Yield(result = yielded) = driver.yield_now().await;
    (v = x, t = t)
};

Held = tracked type (gc: Ref(GroupCell(hold, 1))) {
    Held(seated: 0 List(Option(hold.Args)), group: Group(gc, seated)),
};

spawn_one = async function (gc: Ref(GroupCell(hold, 1)), opened: Group(gc, driver.empty_seats(1, A = hold.Args))) -> (n: u64, held: Held(gc)) {
    (placed = got) = driver.place(at = gc, fut = hold(x = 21, t = .Ticket), F = hold, n = 1, group = opened);
    .Ok(value = (s, cell = seat, run, step, at_seat = at_seat, ids = ids, kept = kept, sid = sid, first = first, begun = begun, seen = seen, nm = nm, stake = sealed, words = words, ender = ender, waiter = waiter, placing = placing)) = got else {
        .Error(reason = (fut = back, group = full)) {
            .Future(args = (t = tb)) = back;
            .Ticket = tb;
            (n = 1, held = .Held(group = full))
        }
    };
    .Spawn(key, held = promised) = driver.member_spawn(cell = seat, run, step, F = hold, head = gc.head.ref, ids = ids, part = memory.part_half(kept), sid = sid, first = first, begun = begun, seen = seen, n = nm, stake = sealed, words = words, ender = ender, waiter = waiter).await;
    (group = again) = driver.placed(F = hold, head = gc.head.ref, s, n = 1, at = gc, is = .Refl, cell = seat, at_seat = at_seat, ids = ids, kept = kept, placing = placing, held = promised);
    (n = 0, held = .Held(group = again))
};

parent = async function (gc: Ref(GroupCell(hold, 1)), opened: Group(gc, driver.empty_seats(1, A = hold.Args))) -> (n: u64, held: Held(gc)) {
    (n = got, held = back) = spawn_one(gc, opened = opened).await;
    (n = got, held = back)
};

main = function () -> u8 { 0 };
```

## 36. `exit` in an async body after `driver.place`

Looked at, still open. It reproduces as written. `exit` takes the `host`
that `place` gave back, and the end of the `else` branch still asks a
`Host` for the plain function's own result: the branch is not read as
one that gives an `Exited` there, as it is where the `.Error` stands at
the end of the body.

Open. In `spawn_one` of 35, with the result `Result((n: u64, held:
Held(gc)), Exited)` and the `else` branch `.Error(reason = (fut = back,
group = full)) { .Error(reason = exit(status = 1)) }`: LUS4018, "no
`effects.Host(append(_, done))` is in scope for `host`: `host` went to
`place` ..., ... went to `exit`". An async function that yields, then calls
`puts` and gives `.Error(reason = exit(status = 1))`, checks.

## 37. A loop whose states are typed by another state, around a `join_next`

Open, not reduced. A loop with `tail: 0 Array(u64, sub(16, mul(4,
nat(item))))`, `full: Filled(tail)` and `rest: Access(at_offset(data,
mul(4, nat(item)), ...), tail)` beside the group's state: with a `place` in
the loop, LUS9002 at the async function; with the only stop a `join_next`,
LUS2001 at that `await`, "expected `Eq(f#3, cast(value = f#3))`, found
`Eq(f#3, f#3)`", the shape of 10. The three packed in one indexed tracked
state, `Rest(nat(item))`, check (and reach 33).

## 38. A proof the checker decided over the whole scope, among a child's arguments

Fixed: the goal `Filled(before)` held the open length proof of the list
given for `before`, which named every local, so the hole was closed over
all of them; that proof is now decided first, where it stands (lang.md
3.1, "When"); fixture `build/a_proof_left_out_among_a_childs_arguments`.
Still open beside it: with the proofs of `read_line`'s reply also left out
of its pattern (`below`, `full`), the function is LUS9002 at its
definition, with or without this fix.

Was open. A proof binder of the child left out, `full: Filled(before)` of
`io.read_line`, is a decided hole applied to every local in scope:
`perform#`, `thread`, `host` and the bindings with no name. A state cannot
name them, so the stop keeps no equation of the child's arguments (15), and
the parent gets the result at `ra#k`: `expected Open(args#.file,
NonBlocking), found Open(ra#0.file, ra#0.waits)`, or LUS9002 where it awaits
`write_all` after. The proof given by name, `full = full`, `within =
under`, checks: one async function then awaits `read_line` and then
`write_all` on one buffer and gives the buffer and the `Open` back. A fix
reads only what the decision read, or keeps such a component as a field of
its own read off `a#k`.

```lus
(Event, Host) = std.effects;
(Ref, Access) = std.memory;
(Descriptor, Open) = std.system;
driver = std.driver;
io = std.io;

reads = async function (file: Descriptor, room: Ref(Array(u8, 16)), blank: 0 Array(u8, 16), full: Filled(blank), open: Open(file, .NonBlocking), access: Access(room, blank))
    -> (long: usize, open: Open(file, .NonBlocking), after: 0 Array(u8, 16), access: Access(room, after)) {
    (filled = long, below = under, after = heard, full = got_full, open = read_open, access = read_access) =
        io.read_line(file, size = 16, buffer = room, held = 0, delimiter = 10, bound = driver.no_bound, before = blank, open = open, access = access).await;
    (long, open = read_open, after = heard, access = read_access)
};

main = function () -> u8 { 0 };
```

## 39. A group member that awaits a child does not build

Fixed: `lus_core`'s layout walk cut any former met inside itself, even at
other parameters (`Frame` of a child inside `Frame` of the parent); it now
cuts only a former at the same or larger parameters (lang.md 5); fixture
`build/a_member_that_awaits_a_child_in_a_group_on_evented`.

Was open. `a_bounded_map_in_two_seats_on_evented` with `double` doing `y =
pause().await;`, `pause = async function () -> u32 { yield; 1 }`, checks,
and `lus build` gives LUS9003, "the size or the alignment of a closed type
does not compute", at `std/driver.lus` `(n = stride) =
memory.size_word(T = TaskCell(F = F));`. So a handler in a group cannot
await `read_line` and `write_all`; `an_echo_server_in_two_seats_on_evented`
writes its read and its write as requests of its own.

## 40. The kernel reads another problem where a group cell is allocated in the body

Open, not reduced, and moot while 39 stands. A server that allocates its
`GroupCell` and calls `open_group` itself, with a member that awaits a
child: LUS7001 at `serve#step`, "reads another problem for a decided hole
than its certificate was found for", "fact 0, read from hypothesis 0; the
checker read 1 unknowns and the kernel 2". It checks where the member
awaits no child, or where the cell comes in as arguments.

## 41. A request that takes a token the reply before gave is refused by the kernel

Fixed: what index unification gave a pattern variable (the reply's own
`file` and `waits`) is kept as its value where an `await` sees it, as a
binding's is, so `Await2` keeps `back` at `Open(f#0, .NonBlocking)`;
fixture `build/a_request_takes_the_token_the_reply_before_gave`.

Was open, looked at only. `twice#Asks` builds the second request as
`.Ready(f#0, .NonBlocking, f#3, ...)` off `Await2(f#0, f#1, f#2, f#3)`,
where `f#3` is the first reply's `open`, kept beside erased fields that
stand for the reply's own `file` and `waits`; the next step is to read the
field types of `Await2` the kernel checks `Asks` against.

Was open. LUS7001 at `twice#Asks`, "the type of this term is not the type its
place asks for". Binding the reply's `file` and `waits` and matching their
equations does not help. `back` passed through `keep = function (file,
open: Open(file, .NonBlocking)) -> (open: Open(file, .NonBlocking)) { (open)
}` before the second request checks.

```lus
(Event, Host) = std.effects;
(Request) = std.driver;
(Descriptor, Open) = std.system;
driver = std.driver;

twice = async function (file: Descriptor, open: Open(file, .NonBlocking)) -> (n: u8, open: Open(file, .NonBlocking)) {
    first: Request = .Request(op = .Ready(file, interest = .Readable, waits = .NonBlocking, open = open, free = .Unit), bound = driver.no_bound);
    reply = first.await;
    .Ready(open = back) = reply;
    second: Request = .Request(op = .Ready(file, interest = .Readable, waits = .NonBlocking, open = back, free = .Unit), bound = driver.no_bound);
    answer = second.await;
    .Ready(open = again) = answer;
    (n = 1, open = again)
};

main = function () -> u8 { 0 };
```

## 42. An async root that spawns a group server is too deep

Open, not reduced. An async root that spawns a server that places its
handlers in a group, sleeps, cancels it and joins it: LUS9002, with a
handler that does nothing and a server that only places one. A server
whose loop holds the cell of a client task it spawned, its access before
the spawn and the task after, hits it too. So
`an_echo_server_in_two_seats_on_evented` runs the server as the root of
`block_on`, stops it by the deadline of its accept, and has `main` be the
client.

## 43. A `join_next` waited before `next` can miss a member that ended

Fixed: `join_next` is now an async function of `std/group.lus`, generic in
the machine, that looks at `ended & live` first (`driver.ended_mask`) and
asks the `.JoinNext` request (`driver.wait_next`) only where no member
ended; fixture `build/a_member_that_ended_before_the_wait_on_evented`.

Was open, a driver defect. On `evented`, a turn that waits `join_next` first
and calls `next` after hangs in `kevent` where a member ended before the
wait: the end was written, and nothing wakes the wait. `next` first, and
`join_next` only on `.NotYet`, as the comment on `join_next` in
`driver.lus` says, works. `a_bounded_map_in_two_seats_on_evented` and
`a_race_of_two_tasks_in_a_group_on_evented` wait first and pass only
because their members end later.

## 44. Smaller ones, from the server

- An array local of an async body lent to an awaited child: LUS4018, "no
  access to `room`".
- An `alloca` buffer lent to an awaited child: LUS4018, the record of slots
  wants the cell `.Uninit`.
- `.CancelAll = ....await` in a binding with `else`: LUS2043. A `match`
  checks.
- One LUS9003, "an id that this store does not hold", at a function that
  was right, while another definition had an error.
- `driver.reseat(seated, nat(s), .Some(value = (conn)))` after `placed`:
  LUS4023, "`f#15.open` does not leave this branch", the shape of 24.
  `seated` left out, and found, checks.
- `driver.place` does not say the seat it took was empty: the `none` fact
  of `Placing` is not `pub`, so a program cannot prove that every member it
  placed comes back before `Drained`, and checks a count at run time.


# Defects found by the async benchmarks

Each program is checked with `lus check --root std=std` at the head of
`bench/async`. The benchmarks are in `bench/async/`; each section says
which one it blocks and what the benchmark does instead.

## 45. A task that is spawned and opens a group is too deep

Fixed (`4f405e22`), with `build/a_spawned_task_that_opens_a_group` and
`holes/ok/a_depth_of_a_type_that_names_one_type_many_times`. The walk of
lang.md 3.6 (`lus_core::walk`, `lus_kernel::formation`), which `NoMask`
and `depth` holes run, read a `type` again at every mention: the type of
the root's cell holds the spawned task's frame, which holds the group's
cell, its seats and the leaf's cell, each naming the same types at the
same parameters many times, and read as a tree it passed the 10,000
formers of the limit. A `type` read to its end at parameters that name no
binder the walk opened now adds nothing where it is met again, in the
checker and in the kernel (lang.md 3.6). The program below then met 47's
LUS5003, fixed on `fix/async-ends`; with both it checks, builds and
runs, at 2.5 million unfoldings and 271 MB peak for `lus check`.
`skynet_*.lus` is a tree of spawned tasks: the root places the nodes in a
group of ten seats, each node its leaves in a group of its own. A full
tree of six levels would have every task alive at once on `evented` and
`ring`, past their 256 seats (51).

Was open. 42 reduced: a root spawns, with `driver.spawn`, a task that opens a
group of one seat, places one member that does nothing, and drains the
group. LUS9002 at the root, on `inline`. The same task run as the root of
`block_on` checks (`bench/async/skynet_*.lus`, `many_*.lus`).

Blocks skynet as a tree: a node that spawns nodes that spawn leaves.
`skynet_*.lus` runs one level, a hundred thousand nodes one after another,
each the root of its own `block_on`, each spawning ten leaves in a group
of ten. C and Rust run the same shape, and the whole tree of a million
leaves as `skynet_full`.

```lus
(Event, Host, Exited, exit, open_heap, close_heap) = std.effects;
(TaskCell) = std.driver;
(inline) = std.inline;
memory = std.memory;
driver = std.driver;

leaf = async function (base: u64) -> u64 {
    base
};

(Ref, Alloc) = std.memory;
(GroupCell, Group) = std.driver;
(join_next) = std.group;

Held_leaf = tracked type (gc: Ref(GroupCell(leaf, 1))) {
    Held(seated: List(Option(leaf.Args)), group: Group(gc, seated)),
};

// Spawns the ten leaves from `base` and adds what they give.
mid = async function (base: u64) -> u64 {
    open_heap();
    .Some(value = (at = gc, alloc = owned)) = memory.alloc(T = GroupCell(leaf, 1)).made else {
        .None {
            close_heap();
            0
        }
    };
    close_heap();
    (group = opened) = driver.open_group(at = gc, count = 1, F = leaf, n = 1);
    loop (
        item: u64 = 0,
        sum: u64 = 0,
        ran: List(Event) = .Nil,
        held: Held_leaf(gc) = .Held(seated = driver.empty_seats(1, A = leaf.Args), group = opened),
        cell_alloc: Alloc(gc) = owned,
        host: Host(append(ran, done)),
    ) unbounded {
        .Held(seated = seated, group = group) = held;
        match item < 1 {
            .Yes {
                x = add_wrap(a = base, b = item).sum;
                (placed = got) = driver.place(at = gc, fut = leaf(base = x), F = leaf, n = 1, group = group);
                .Ok(value = (s, cell = seat, run, step, at_seat = at_seat, ids = ids, kept = kept, sid = sid, first = first, begun = begun, seen = seen, nm = nm, stake = sealed, words = words, ender = ender, waiter = waiter, placing = placing)) = got else {
                    .Error(reason = (fut = back, group = full)) {
                        .Future = back;
                        self(item = 1, sum, held = .Held(seated = seated, group = full))
                    }
                };
                .Spawn(key, held = promised) = driver.member_spawn(
                    cell = seat,
                    run,
                    step,
                    F = leaf,
                    head = gc.head.ref,
                    ids = ids,
                    part = memory.part_half(kept),
                    sid = sid,
                    first = first,
                    begun = begun,
                    seen = seen,
                    n = nm,
                    stake = sealed,
                    words = words,
                    ender = ender,
                    waiter = waiter,
                ).await;
                (group = again) = driver.placed(F = leaf, head = gc.head.ref, s, n = 1, at = gc, is = .Refl, cell = seat, at_seat = at_seat, ids = ids, kept = kept, placing = placing, held = promised);
                self(item = item + 1, sum, held = .Held(seated = driver.reseat(seated, nat(s), .Some(value = (base = x))), group = again))
            }
            .No {
                (group = looked) = join_next(at = gc, bound = driver.forever, group = group).await;
                (next = answer) = driver.next(at = gc, F = leaf, n = 1, group = looked);
                match answer {
                    .Answered(s = done_seat, cell = done_cell, args = got_args, result = finished, joining = joining) {
                        (got = value, access = emptied) = memory.move_out(at = done_cell.result.ref, T = leaf.Output(got_args), access = finished);
                        (group = released) = driver.release(at = gc, s = done_seat, cell = done_cell, F = leaf, n = 1, args = got_args, joining = joining, result = emptied);
                        self(item, sum = add_wrap(a = sum, b = value).sum, held = .Held(seated = driver.reseat(seated, nat(done_seat), .None), group = released))
                    }
                    .NotYet(group = waiting) { self(item, sum, held = .Held(seated = seated, group = waiting)) }
                    .Threaded(s = away_seat, cell = away_cell, task, ids = away_ids, m = away_m, away = away) {
                        .Join(held = joined) = driver.join(task, bound = driver.forever).await;
                        (group = again) = driver.rejoined(F = leaf, n = 1, at = gc, s = away_seat, cell = away_cell, ids = away_ids, m = away_m, away = away, held = joined);
                        self(item, sum, held = .Held(seated = seated, group = again))
                    }
                    .Drained(group = empty_group, empty = empty) {
                        driver.close_group(at = gc, F = leaf, n = 1, group = empty_group, empty = empty);
                        open_heap();
                        memory.free(at = gc, alloc = cell_alloc);
                        close_heap();
                        sum
                    }
                }
            }
        }
    }
};




// Spawns a leaf and joins it.
spawner = async function () -> u64 {
    (heap = mine) = open_heap();
    (made, state = after) = memory.alloc(T = TaskCell(mid, (base = 7)), state = mine);
    .Some(value = (at = cell, access = cell_access, alloc = owned)) = made else {
        .None {
            close_heap(heap = after);
            0
        }
    };
    close_heap(heap = after);
    (run, step, sid = sid, first = first, begun = begun, seen = seen, n = n, stake = whole, fact = sealed, words = words, ender = ender, waiter = waiter) =
        driver.prepare(fut = mid(base = 7), at = cell, F = mid, args = (base = 7), cell = cell_access);
    .Spawn(key, held = promised) = driver.spawn(at = cell, run, step, sid = sid, first = first, begun = begun, seen = seen, n = n, stake = whole, words = words, ender = ender, waiter = waiter).await;
    (task) = driver.spawned(at = cell, key, held = promised);
    .Join(result = joined, held = back) = driver.join(task, bound = driver.forever).await;
    driver.ended(at = cell, held = back, joined = driver.surely(joined));
    (got) = memory.move_out(at = cell.result.ref);
    open_heap();
    memory.free(at = cell);
    close_heap();
    got
};



main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = here)) = driver.open(D = inline).made else { .None { .Error(reason = exit(status = 1)) } };
    .Some(value = (at = root)) = memory.alloc(T = TaskCell(spawner, .Args)).made else {
        .None { .Error(reason = exit(status = 1)) }
    };
    .Ok(value = (rt = again)) = driver.block_on(fut = spawner(), at = root, rt = here, D = inline) else {
        .Error(reason) { .Error(reason) }
    };
    memory.free(at = root);
    driver.close(rt = again);
    close_heap();
    .Ok(value = { })
};
```

## 46. A child that spawns a task and joins it cannot be awaited

Fixed, with `an_awaited_child_spawns_a_task_and_joins_it`. The erased
position was `F: 0 Machine` of `child#`, through which the plain function
awaits a future: `spawner`'s step mentions functions of `driver.lus`
whose loops are `unbounded`, so it may not end, and lang.md 2.8 let a record
holding it stand in an erased position only as an argument of a type former.
A call
through a field whose type takes or gives a token is no term (rule 6 of
1.3), so erased and tracked code never run it: 2.8 now leaves such a field
out where code has to end (`CheckInfo::code_only`, filled where type
formers are checked, and `lus_kernel::ending::check_code_only`). The table
of what may not end still counts every field in a definition that runs, and
only the others in one erased or tracked by its type, where the families of
a machine that names the child stand. `pingpong_*.lus` and `skynet_*.lus`
now await each round or node as a child, under one `block_on`. Refused
still: `a_record_whose_endless_field_is_typed_by_a_parameter_in_a_proof`.

Was open, the form of 18 for a child with no loop. `parent` awaits `spawner`,
which spawns a leaf with `driver.spawn` and joins it: LUS5003, "something
that may not end is in an erased position", at the `await`. The join at
`driver.forever` is what may not end. Run as the root of `block_on`,
`spawner` checks.

Blocks a round of pingpong, or a node of skynet, awaited as a child of a
root that loops over them. `pingpong_*.lus` and `skynet_*.lus` loop in
`main` instead, one `block_on` per round or node, and C and Rust do the
same (`rt.block_on` per round on tokio).

```lus
(Event, Host, Exited, exit, open_heap, close_heap) = std.effects;
(TaskCell) = std.driver;
(inline) = std.inline;
memory = std.memory;
driver = std.driver;

leaf = async function (x: u64) -> u64 {
    x
};

// Spawns a leaf and joins it.
spawner = async function () -> u64 {
    (heap = mine) = open_heap();
    (made, state = after) = memory.alloc(T = TaskCell(leaf, (x = 7)), state = mine);
    .Some(value = (at = cell, access = cell_access, alloc = owned)) = made else {
        .None {
            close_heap(heap = after);
            0
        }
    };
    close_heap(heap = after);
    (run, step, sid = sid, first = first, begun = begun, seen = seen, n = n, stake = whole, fact = sealed, words = words, ender = ender, waiter = waiter) =
        driver.prepare(fut = leaf(x = 7), at = cell, F = leaf, args = (x = 7), cell = cell_access);
    .Spawn(key, held = promised) = driver.spawn(at = cell, run, step, sid = sid, first = first, begun = begun, seen = seen, n = n, stake = whole, words = words, ender = ender, waiter = waiter).await;
    (task) = driver.spawned(at = cell, key, held = promised);
    .Join(result = joined, held = back) = driver.join(task, bound = driver.forever).await;
    driver.ended(at = cell, held = back, joined = driver.surely(joined));
    (got) = memory.move_out(at = cell.result.ref);
    open_heap();
    memory.free(at = cell);
    close_heap();
    got
};

parent = async function () -> u64 {
    got = spawner().await;
    got
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = here)) = driver.open(D = inline).made else { .None { .Error(reason = exit(status = 1)) } };
    .Some(value = (at = root)) = memory.alloc(T = TaskCell(parent, .Args)).made else {
        .None { .Error(reason = exit(status = 1)) }
    };
    .Ok(value = (rt = again)) = driver.block_on(fut = parent(), at = root, rt = here, D = inline) else {
        .Error(reason) { .Error(reason) }
    };
    memory.free(at = root);
    driver.close(rt = again);
    close_heap();
    .Ok(value = { })
};
```

## 47. A group's member whose loop is `unbounded` is refused where it is placed

Fixed with 46, with `a_group_member_whose_loop_is_unbounded`. The erased
positions were the machine in `level_of`, `spawned_into` and the other
families of `driver.lus` that `place` and `member_spawn` put in the types
of the parent's states, and the parent's own families, which the table
said may not end for naming the member. The echo servers' handlers loop
`unbounded`.

Was open, the form of 18 for a member. `bench/async/echo_evented.lus` with
`unbounded` on the handler's loop, in place of the count `budget` it has:
LUS5003 at `serve`, the async function that places the handler. A
function that only names `GroupCell(spin, 1)` of such a member checks, so
it is the place, or `member_spawn`, that takes the machine in an erased
position.

Blocks a connection handler that serves until its peer closes. The
echo servers count down from 2^40 requests, a turn of the loop that no run
reaches, one compare and one subtraction a request.

## 48. A child whose result is typed by its arguments, awaited in a loop, keeps them unread

Fixed (`ac41630e`), with `build/a_loop_echoes_through_read_exact_and_write_all`.
The state kept no equation for a child's arguments that named a state of
a loop around the `await`; it now keeps them as any other value, since
the loop written again where the step resumes starts each state from its
field (lang.md 4.11). A token state the turn handed to the child is not in
scope where the child waits again in that turn: the state written there
names the field the resumed state held it in. The program below and the
one with `write_all` after the read check.

Left: the echo handlers of `bench/async/` still await `.Read` and
`.Write` requests. Written over `io.read_exact` and `io.write_all`, the
handler's `handle#step` spends 23 million evaluated calls, past the 10
million of a definition (LUS9002). Measured: one child awaited in a loop,
1.9 million (`pulls#step` below); two children in sequence, 1.9 million;
two children in a loop, 9.06 million, just under the limit; the handler,
which also carries its `Alloc` and a count, 23 million. A sampling profile
spreads it over the elaboration of the step: the loop is written again at
each of the two resumes with the code after it, and the reads of the
tokens in scope (`tokens::scope::read_under`, `tokens::walk`,
`roles::class_here`) run at each statement of each copy.

Was open, the form of 15 in a loop. `io.read_exact` awaited at each turn of a
loop: its `after` is `Array(u8, nat(ra#0.size))`, where `ra#0` is the
child's arguments the state kept, and does not meet the loop's
`Array(u8, 32)` (LUS2001). Written with `write_all` after it, as an echo
handler is, the handler is LUS9002 instead. The same calls outside a loop
check (`an_echo_server_in_two_seats_on_evented`).

Blocks an echo handler over `io.read_exact` and `io.write_all`. The echo
servers await `.Read` and `.Write` requests directly and echo what each
read gives, which is what an echo server does.

```lus
(Event, Host) = std.effects;
(Ref, Access) = std.memory;
(Descriptor, Open) = std.system;
driver = std.driver;
io = std.io;

// Reads 32 bytes at each turn until a read comes short, and gives how many
// reads came whole.
pulls = async function (file: Descriptor, room: Ref(Array(u8, 32)), first: 0 Array(u8, 32), filled: Filled(first), open: Open(file, .NonBlocking), access: Access(room, first))
    -> (n: u64, after: 0 Array(u8, 32), open: Open(file, .NonBlocking), access: Access(room, after)) {
    loop (
        n: u64 = 0,
        content: 0 Array(u8, 32) = first,
        full: Filled(content) = filled,
        ran: List(Event) = .Nil,
        host: Host(append(ran, done)),
        usable: Open(file, .NonBlocking) = open,
        whole: Access(room, content) = access,
    ) unbounded {
        (got, after = heard, full = heard_full, open = read_open, access = read_access) =
            io.read_exact(file, size = 32, buffer = room, bound = driver.no_bound, before = content, full = full, open = usable, access = whole).await;
        .Yes = got == 32 else { .No { (n, after = heard, open = read_open, access = read_access) } };
        self(n = add_wrap(a = n, b = 1).sum, content = heard, full = heard_full, usable = read_open, whole = read_access)
    }
};

main = function () -> u8 { 0 };
```

## 49. A bound the checker finds for a request, or a hole bound to a name, is "a value with no name"

Fixed in the message (`19f1bc72`), with
`check/fail/a_request_that_names_a_fact_a_pattern_left_out`. The checker
finds `within`; what it reads is the proof of `count < 33`, which the
pattern `.Yes = count < 33` left out, a local with no name, and the state
keeps what a request names by its name. With the proof named,
`.Yes(proof = below) = count < 33`, `within` left out checks. LUS2044 now
names the fact and the pattern that left it out, with that fix, so
LUS2020's "leave it out" holds. `fits: Le(...) = _;` is no fix: the
binding reads through to the same fact. Left: the checker naming the
fact itself (rationale.md 2.5 says why it does not yet).

Was open. A `.Write` request whose `within`, that the count is at most the
buffer, is left for the checker to find from `count < 33`: LUS2044, "this
request names a value with no name, which the state keeps a copy of", at
its `await`. `fits: Le(nat(count), 32) = _;` and `within = fits` give the
same. A proof term written out, `le_pred_both(below)` from
`.Yes(proof = below) = count < 33`, checks. LUS2020 says "`within` is
found by the checker: leave it out", so the first form is the one the
messages lead to.

```lus
(Event, Host) = std.effects;
(Ref, Access) = std.memory;
(Request) = std.driver;
(Descriptor, Open) = std.system;
driver = std.driver;

// Reads what is there into a buffer of 32 bytes, and writes those bytes
// back. The write's `within`, that the count is at most 32, is left for the
// checker to find from `count < 33`.
once = async function (file: Descriptor, room: Ref(Array(u8, 32)), content: 0 Array(u8, 32), full: Filled(content), open: Open(file, .NonBlocking), access: Access(room, content))
    -> (n: u64, after: 0 Array(u8, 32), open: Open(file, .NonBlocking), access: Access(room, after)) {
    asked: Request = .Request(op = .Read(file, buffer = room, size = 32, waits = .NonBlocking, open = open, free = .Unit, n = 32, before = content, access = access, whole = .Refl, full = full), bound = driver.no_bound);
    reply = asked.await;
    .Read(result = came, open = read_open, after = now, access = read_access, still = still) = reply else {
        .ReadStopped(open = back, after = left_at, access = given) { (n = 0, after = left_at, open = back, access = given) }
    };
    .Ok(value = .Came(count)) = came else { .Error { (n = 0, after = now, open = read_open, access = read_access) } };
    .Yes = count < 33 else { .No { (n = 0, after = now, open = read_open, access = read_access) } };
    wanted: Request = .Request(op = .Write(file, buffer = room, count, waits = .NonBlocking, open = read_open, free = .Unit, n = 32, cells = now, access = read_access, full = still), bound = driver.no_bound);
    answer = wanted.await;
    .Write(open = wrote_open, access = wrote_access) = answer;
    (n = 1, after = now, open = wrote_open, access = wrote_access)
};

main = function () -> u8 { 0 };
```

## 50. Two long-lived tasks cannot signal each other, and there is no channel

Fixed on `feat/channel`. A bell is rung any number of times and a wait
takes one ring, so one bell carries every signal between two long-lived
tasks. `std/channel.lus` is a channel of `n` cells from one sender to one
receiver (lang.md 4.11). `evented` and `ring` park a task that waits on a
bell, where they blocked their thread in `wait_bell`: a ring from a task of
the same loop costs no system call. With 8 fixed, a task whose arguments
hold the channel's tokens is joined after any `await`, and with 18 fixed
(`fix/async-ends`) its loop may be `unbounded`.
`prodcons_{inline,evented,workers}.lus` and
`pingpong_long_{evented,workers,ring}.lus` use it, and
`a_channel_carries_numbers_between_two_tasks_on_{inline,workers,evented,ring}`
test it. Left: a message must be objective (no `Access` through a channel);
`inline` cannot run two tasks that answer each other, and its producer must
fit its messages in the ring; on `ring` a ring from another thread is seen
within a tick of 1 ms where the loop sleeps (no doorbell there yet).

Was:

Not a new defect: 8, open. A bell rings once, and its `Listen` and `Ring`
come back together only where one task holds both: a task that was given
one gives it back at its end, through the join. So a value or a signal
goes from one long-lived task to another only through a new bell for each
message, whose token the receiver must already hold: given at its spawn.
A task whose arguments hold a token loses the alignment of its cell
across any `await` between its spawn and its join (8), so even the round
"ring `ping`, wait on `pong`, join" is refused; and a member of a group
loses such arguments at the spawn's `await` (24).

Blocks pingpong between two long-lived tasks, and producer-consumer, for
which no program is written in Luminus. `pingpong_*.lus` measures what
checks: each round makes one bell, spawns a partner that holds its
`Listen`, rings it and joins the partner; the join is the pong. C and
Rust run that shape, and the two long-lived tasks as `pingpong_long`. A
channel needs a type of its own over an invariant, a library question.

## 51. Smaller ones, from the benchmarks

- Fixed in the message (`4ad06313`), with
  `check/fail/a_name_after_a_loop_that_awaits`. The step writes the code
  after a loop that holds an `await` at each exit of the loop, where the
  loop's names are bound. A name bound again there was LUS2032 with the
  advice to write `mut`; worse, a name outside that a state hides, a
  parameter `n` beside a state `n`, was read as the state with no error,
  and the program printed the state's value. Both are now LUS2044, "the
  code after the loop at line N names `n`, which the loop binds", fix
  another name in the loop. Left: renaming the loop's names in the step,
  which needs to know for each bare argument whether it fills the binder
  of its name (`f(file)`) or a place (`nat(file)`).
  Was: the states of a loop stay in scope after the loop ends: a binding of
  `left` or `count` after a loop that had a state or a binding of that
  name is LUS2032, "a binding takes a name already in scope".
- A tuple that leaves a loop from an `else`, `(served, open = o, access =
  a)`, cannot be typed (LUS2002, "a tuple takes its type from where it is
  used"), and beside it one LUS9003, "an id that this store does not
  hold", at a function that is right (as in 44). Declaring the loop's
  type at its binding checks.
  The LUS9003 is fixed (`f494bb7f`), with
  `elab/fail/a_definition_after_one_that_failed_before_its_keys_were_checked`:
  a definition that failed before its keys were checked left them, with
  unknowns that were gone, to the next one. The LUS2002 is fixed
  (`d4c13a06`), with `build/a_loop_whose_exits_make_its_type` and
  `elab/fail/a_tuple_whose_fields_give_no_type`: a tuple with no type to
  take makes its own from its fields, a later field's type naming a local
  one earlier field holds bare depending on that field (lang.md 2.13).
  Left: the exit the checker reads first gives the loop's type, and the
  checker reads a binding's `else` after the code that follows it; an exit
  whose fields are typed by what its branch defines, `Array(u8, reply.n)`
  in the old echo handler, then does not meet the others (LUS2001). The
  echo handlers no longer meet it: they read and write through
  `io.read_exact` and `io.write_all` and declare no type, once tuples
  hold a loop's state and an alias at the class of their type
  (`1fe6ecaa`, lang.md 2.13). The rule that skips an exit whose type
  names a value of its own branch is not written.
- A loop in `main` whose turn calls `block_on` cannot leave by
  `.Error(reason = exit(...))`: a constructor of `Result` with nothing
  to give its type (LUS2025), and `match reason { }` on the `Exited` is
  LUS2042. The loop has to be its own function, whose result type names
  the loop's `Loop(D, inst, thread)`.
  Not changed, and left for a decision. The loop's value is a `Result`,
  and its exits are constructors with no type around them (LUS2025, the
  rule of lang.md 2.6); `Result.Ok(value = (rt, sum))` meets the tuple of
  the item above. Declaring the type with holes, `Result((rt: Loop(inline,
  _, _), sum: u64), Exited)`, stops at the state `host: Host(append(ran,
  _))`: the step of lang.md 2.3 that unifies two calls of `append`
  argument by argument pairs `ran` with what the driver did first and
  never goes back (LUS2001, "expected `Nil`, found
  `driver.open(D = inline)._`").
- On `workers`, `.JoinNext` sleeps a tick of 1 ms (`driver.tick`) and
  answers, since a thread has no wait with a deadline. A group that waits
  for its members pays it at each wait: skynet on `workers` takes 8.4 s on
  the wall for 2,000 nodes, against 0.14 s for the same work in C with a
  thread per task.
- `evented` and `ring` end the process, status 70, at a spawn when every
  one of their 256 seats holds a task ("evented: every seat of the loop
  holds a task"); the spawn does not fail. A group holds at most 64
  members (`driver.seat_bit` asks `Lt(nat(s), 64)`).

## 52. The mend of a record whose fact field is a function of a content is an internal error

Fixed, with `a_mend_that_leaves_a_fact_of_the_record_open`. The mend built
the record at the new `len` and left `late` an unknown: a proposition
whose type holds no unknown is answered by a hypothesis in scope (2.3), and
the one in scope speaks of the old `len`. The content went to the core with
the unknown in it, and the core types no unknown: LUS9003. The mend now
reports the field that stays open where the record is checked, LUS2002:
"the field `late` of `q`, where the record is asked whole: no hypothesis in
scope is a `function (i: Nat, past: Le(7, i)) -> ...`". Was open. A record with a field `late: function (i: Nat, past: Le(nat(len), i)) -> Eq(content_at(slots, i), .Uninit)`, written at `len`, gives LUS9003 ("an id that this store does not hold") at the function, not a refusal: the mend cannot build the field as a hole, and should say so. `std/channel.lus` keeps such facts outside its record, in `Holds`.

```lus
(Ref, Access) = std.memory;
Q = type (T: 1 Type, n: Nat) {
    Q(len: u64, slots: Array(T, n),
      late: function (i: Nat, past: Le(nat(len), i)) -> Eq(content_at(slots, i), .Uninit))
};
set = function (T: 1 Type, n: Nat, q: Ref(Q(T, n)), held: 0 Q(T, n), access: Access(q, held))
    -> (after: 0 Q(T, n), access: Access(q, after)) {
    len = q.len;
    mut q.len = 7;
};
main = function () -> u8 { 0 };
```

## 53. A lambda that captures a fact about a value of a generic type runs the checker too deep

Fixed, with `a_generic_lambda_captures_that_its_value_is_filled` (holes/ok).
What a lambda captures is read by 3.8 held at 0. `Filled(item)` is
`FilledRep(layout(T), rep(item))`, a `match` stuck on the layout whose
branches call it again on a piece of the layout and on `value.head`: on
other terms, so the walk read it again on a fresh variable at each level
until the limit, in the core and in the kernel. The rule of 3.6 is now
written and extended: a `match` met again on a piece of what it takes apart
adds nothing, and its other terms may differ where they reduce on neither
side and no fact in scope answered a part (a fact after that is the limit).
The program needs `Capturable(T)` for `slots`, as 2.5 says. Two lambdas
that each capture `filled` check in one function; the test holds both.
`std/channel.lus` has nothing of the workaround left to drop: since its
facts are lists it has no lambda over a cell's index, no `Objective(T)` on a
lambda and no function per fact. Its `Held`, made `Full` by `Solid(T)` at a
read, stays: `Holds` keeps the messages as a list of values with no
`Filled` of each, and a read owes `Full` (3.1). Was open. In a function generic in `T: 1 Type`, a lambda for a field of type
`function (i: Nat, ...) -> ...` that captures `filled: Filled(item)`, or
calls a lemma whose type names `add(k, add(head, len1))`, gives LUS9002 at
the function, where the same call outside the lambda checks; two lambdas
that each check alone are LUS9002 together. `std/channel.lus` works around
it: its facts say `Held`, not `Full`, the lambdas take `Objective(T)`, and
each fact of `Holds` is built by a function of its own. Since the facts of
the queue are lists, `std/channel.lus` has no such lambda left; the limit
stands for any other.


## 54. An async function named `root` is a match on the step's Mask

Fixed in `537335ce`, with `async_functions_named_like_the_binders_of_a_step`.
The parts bound `own#`, which the parser did not intern, so it took the
function's own name: a step of `root` had two binders `root`, and a pattern
matched the Mask. `own#` is interned; the step's thread, Mask and erased
state are `thread#`, `root#` and `state#`, which no program writes. Was open. The driver gives each step `root: Mask(thread, .Top)`, and an async
function whose own name is `root` meets it, as a parameter named `at` meets
the step's own `at` (21): LUS2013, "a match on a value whose type has no
constructors to look at: `invariant.Mask(thread, Top)`", at the function.
Renamed, it checks.

```lus
driver = std.driver;

root = async function () -> u64 {
    .Yield = driver.yield_now().await;
    1
};

main = function () -> u8 { 0 };
```

## 55. One more field in `ring`'s `Run` is past the checker's eight states

Fixed, with `a_goal_that_names_a_record_whose_twelve_fields_are_held`
(holes/ok); the same fix is the one for the ninth word of one type in a
loop's record. The LUS9006 was the 64 moves in front of one statement, not
the eight builds. A problem names an address by its variables, and
`t.front.ref` names only `t`: a goal that named `t` read `apart` of every
two cut fields of one cell type, `n(n - 1)/2` of them, each a move; and a
pair stated as `(a, b)` was read again as `(b, a)` when the scope turned
them around. Two fields of one record are apart by their paths, which the
search reads already, so no fact of them is stated (3.2, 4.6), and a fact
counts in either order. `ring` with `door` checks; moves of `ring.lus`
1654 to 113. The check of the library: moves 3518 to 456, goals asked
14477 to 2203, unfoldings 13.38 M to 10.38 M, peak 400 to 277 MB; the
stated `apart` in the dumps: evented 8490 to 0, ring 9096 to 0. Was open.
`ring.lus` with `door: u64` added after `flying` in `Run`, and
`door = 0` where `block_on` writes the record, gives LUS9006 ("a goal or a
request taken apart or built more than eight times: the facts of the tokens
in scope are more than the checker states in front of one statement") at
`swap_seat`, `swap_sleeper` and every function that takes `Tasks` apart.
Nothing else changes: the record's facts, one per field, are what the
checker counts. `evented`'s took one more field before it did. The doorbell
of `ring` is a parameter of its loop for that reason, and its count of
parked bells shares `grouped` with the groups.

## 56. A loop variable of `Option(R)`, with a token in `R`, kept across an `await`

Open. A loop that carries an `Option` of a record holding a token, matches
it and keeps the payload across an `await`, gives LUS2020 on a name the
compiler made: "write `f#2`: a bare name fills the binder of its name". The
same record as the loop variable itself, or the `Option` matched outside a
loop, checks. The test of a channel that hands cells over sends each cell
from an async function of its own for this reason.

```lus
(Event, Host) = std.effects;
(Ref, Access) = std.memory;
driver = std.driver;

Boxed = type { Boxed(at: Ref(u64), access: Access(at, .Init(5))) };

hold = async function (item: Boxed) -> Option(Boxed) {
    loop (pending: Option(Boxed) = .Some(value = item), ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        match pending {
            .Some(value = got) {
                .Yield = driver.yield_now().await;
                self(pending = .Some(value = got))
            }
            .None { .None }
        }
    }
};
```

## 57. An error in one function is an internal error in the next

Fixed, with `a_definition_that_fails_keeps_its_keys_to_itself`. The `const`s
of a definition and the arguments of its keys are run and checked at its
end, and the tables of them were not emptied where a definition begins, as
its class checks are. A definition that failed before its end left them to
the next one, which checked them at its own end: a key given a variable
before the error was a LUS2030 at the next function, and in
`prodcons_workers` a site whose terms were gone was the LUS9003. Both
tables are emptied where a definition begins. Was open. In `bench/async/prodcons_workers.lus`, a `self` of `produce` that
leaves out the loop's `spins` gives the LUS2020 it should, then LUS9003
("an id that this store does not hold") at `receive`, the async function
after it, which is correct. The second error is not the program's: the
store of the first function's failed elaboration is read by the next. A
lone program of two async functions with the same mistake does not show
it, so it takes a function that names the module's types.

## 58. The LUS9002 of a big loop, not reproduced

Still not reproduced: one more `u64` state, first among the states and
named in each of the 18 `self` of `ring`'s `run_loop` and the 15 of
`evented`'s, checks at `fix/checker-defects`. 55's moves grew with the
tokens in scope of `run_loop` too, which may be what it was. Closed as not
reproduced. While `ring` got its doorbell, one more variable
of `run_loop` gave LUS9002 at the function. At `27fdc4f1`, one more `u64`
variable threaded through every `self` of the `run_loop` of `ring` and of
`evented` checks. Kept so that the next time it shows, its program is
written here.


## 59. `Solid(T)` at a type of class `1` is refused

Fixed with the channel of any message: `Solid`'s binder is `0`. The hole of
`Solid(T)` is a lambda over a value of `T`, and its binder took the class of
`T`, so at a record that holds a token the proof bound the value once and
used it nowhere: LUS4001, "`value` is used 0 times, and its binder says
`1`", at the function that called. A call that passed the proof by hand was
refused too, as a function used at run time. `try_recv` of a channel of
cells and their `Access` met it.

```lus
(Ref, Access, Alloc) = std.memory;

Boxed = type { Boxed(at: Ref(u64), alloc: Alloc(at)) };

g = function (T: 1 Type, x: T, solid: Solid(T)) -> T { x };

h = function (b: Boxed) -> Boxed { g(x = b) };
```

## 60. The step of an async function grows with the square of its children

Fixed on `perf/step-linear`; the numbers after the fix close the section.
Was: measured on the
generated programs of one async function that awaits k children,
`io.read_exact` and `io.write_all` in turn on one buffer, in sequence or
in a loop (`lus check`, the checked profile, Linux x86_64):

| k | statements of `name#step` | `start_machine` in it | calls of the step | instructions of the whole check | peak |
|--:|--:|--:|--:|--:|--:|
| 1 in sequence | 36 | 1 | 0.53 M | 77.0 G | 189 MB |
| 2 in sequence | 75 | 3 | 1.90 M | | 191 MB |
| 3 in sequence | 126 | 6 | 4.39 M | | 250 MB |
| 4 in sequence | 189 | 10 | 8.28 M | 118.7 G | 357 MB |
| 1 in a loop | 57 | 2 | 1.93 M | 83.7 G | 190 MB |
| 2 in a loop | 146 | 7 | 9.06 M | 118.1 G | 330 MB |
| 3 in a loop | | | > 10 M, LUS9002 | | 343 MB |

Instructions are callgrind's, of the whole `lus check` with `std`; the step
is the difference between rows. Two things grow:

- The copies. At each child's `await` the step writes the code after it
  twice: where the child ends at its first step (the start path) and in the
  branch that resumes the child after a stop. Each copy holds the next
  child's start path, so the code after child j is written j times:
  `start_machine` appears 1, 3, 6, 10 times. In a loop, the loop is
  written again at each resume, with its whole body, so the copies
  multiply again.
- The cost of a statement, 15,000 calls at k = 1 and 44,000 at k = 4. A
  sampling profile taken while the step alone is checked puts most of it
  in the move of the child's result out of its slot and in the reads of
  the tokens in scope (`tokens::scope::read_under`, `roles::class_here`);
  the statements a move retries waste little (2 M calls, nested, of 574 M
  at k = 4).

The generated code follows the copies: the runtime IR of the step of
`a_loop_echoes_through_read_exact_and_write_all` (two children in a loop)
is 312 instructions, of `a_line_read_and_written_back_by_one_async_function`
(two in sequence) 190; skynet's `tree#step` 540 and `mid#step` 416. The
peak of `lus check` of skynet, 304 MB, is 188 MB of `std/driver.lus` and
82 and 35 MB of those two steps.

The fix that makes it linear: each child's continuation is written once,
a function the start path and the resume both call in tail position, and
a loop's turn is a function the loop and each continuation call, with the
measure handed on (lang.md 2.14 already reads a loop so). The echo
handlers of `bench/async/` over `io.read_exact` and `io.write_all` wait on
it: their step spends 23 M calls, past the 10 M of a definition.

The fix (lang.md 2.5, rationale.md 2.5). The code after each `await` is a
part of the step, `name#afterN`, and each loop that holds an `await` is a
part, `name#loopN`. The start path and the resume of a stop both call the
stop's part in tail position; a back edge calls the loop's part, and an
exit of the loop flows into the code after it. Parts stand latest first,
so a part calls only parts after it and none is recursive. A part takes
the `Host` at `append(ran#, done)` over the step's own trace, so its
result type is the step's and the call is a jump. Each piece of the body
is written once: in the step, in the part after the `await` before it, or
in the loop's part.

After, with the same programs and the same counts (calls are the sum of
the step and its parts; `rir` counts the instructions of the step and its
parts in `lus dump rir`, the lines in a block):

| program | calls before | calls after | peak before | peak after | callgrind before | callgrind after |
|--|--:|--:|--:|--:|--:|--:|
| 1 in sequence | 0.53 M | 0.53 M | 184 MB | 185 MB | 76.9 G | 56.1 G |
| 2 in sequence | 1.90 M | 1.18 M | 184 MB | 185 MB | | |
| 3 in sequence | 4.40 M | 1.77 M | 245 MB | 183 MB | | |
| 4 in sequence | 8.31 M | 2.41 M | 352 MB | 184 MB | 119.1 G | 67.1 G |
| 1 in a loop | 1.93 M | 0.94 M | 185 MB | 185 MB | 83.8 G | 57.9 G |
| 2 in a loop | 9.07 M | 3.15 M | 325 MB | 186 MB | 118.8 G | 68.7 G |
| 3 in a loop | > 10 M, LUS9002 | 5.75 M | 338 MB | 188 MB | | |

The parts of `std/io.lus` the programs check: `write_all` 1.74 M to
0.45 M, `read_exact` 1.95 M to 0.43 M, `read_line` 2.49 M to 0.52 M.

| bench program | step before | after | rir before | rir after | peak before | after |
|--|--:|--:|--:|--:|--:|--:|
| echo, `serve` | 2.09 M | 0.57 M | 442 | 152 | | |
| echo, `handle` over `read_exact`, `write_all` | 23 M, LUS9002 | 3.35 M | | 187 | | |
| echo on evented, whole check | | | | | 282 MB | 275 MB |
| echo on workers, whole check | | | | | 232 MB | 185 MB |
| skynet, `tree` | 3.33 M | 0.87 M | 432 | 182 | | |
| skynet, `mid` | 2.81 M | 0.71 M | 338 | 151 | | |
| skynet on evented, whole check | | | | | 343 MB | 271 MB |
| skynet on inline, whole check | | | | | 298 MB | 183 MB |

Callgrind of `lus check` of `echo_evented.lus`: 186.0 G before (the
handler over requests, with its type declared), 118.5 G after (over
`read_exact` and `write_all`). Of `skynet_evented.lus`: 138.4 G before,
102.6 G after. Each check holds the `std` of its own commit; much of the
drop in the rows of one child is the parts of `std/io.lus` the programs
check. The children past the first cost 42.2 G before and 11.0 G after
in sequence (4 against 1), 35.0 G before and 10.8 G after in a loop (2
against 1).
`a_loop_echoes_through_read_exact_and_write_all`: rir 269 to 143.
`a_line_read_and_written_back_by_one_async_function`: 159 to 116. Over
the 77 build programs whose IR changed, the steps and their parts went
from 33,277 instructions to 22,061; a step with one `await` gains the
call of its part, 10 to 40 instructions.

Left:

- The loop's part still grows faster than its children: 0.74 M, 2.29 M,
  4.26 M for 1, 2, 3 children a turn. `3817d97b` keeps a token read
  through settled definitions past other solutions: 0.39 M, 1.26 M, 2.40 M,
  and the whole check of 3 children a turn 80.2 G to 75.4 G instructions
  (token reads 11.6 G to 6.9 G, `class_here` 8.2 G to 4.5 G). What grows
  after it is `Decide::decide` (16.4 G), the scope read again at each new
  site (`read_site`, 5.3 G) and the closure over every equation in scope
  (6.4 G). Before that change the cause read so: Each goal of decided arithmetic
  reads every hypothesis in scope (lang.md 3.1), and a turn holds the
  facts of each child before it: hypotheses read per goal go 46, 136,
  239. That is the cost of a statement, not copies; an index of the
  hypotheses by the terms they name would make it flat.
- A stop's part is called once when only the resume reaches it (a
  request's `await`): the part could be written in the resume, and the
  step would save the call and its arguments.
- A `match` whose branches each await still writes the code after the
  `match` in each branch that goes on.

## 61. Two masks whose low bits agree hang the build

Fixed, with `two_masks_that_agree_on_their_low_bits`. Found on `ring`, whose
lowering never ended where `grouped_of` took `t.grouped & 4294967295`. The
type of `x & m` names `bitwise(.And, bits(W64), pattern(x), pattern(m))`,
and `bitwise` unfolds to `add(bit(..), add(rest, rest))` at each bit. Two
such types whose masks agree on their low `k` bits compared the two `rest`
twice at each of those bits, once by the arguments of `add` and once in what
`add` unfolds to: `2^k` comparisons. The backend's keys of types compare
every type it lays out against the keys before it, so `& 4294967295` beside
`& 2147483647` never ended; 16 bits took 16 s. The checker hung on a
mismatch of two such types, and the kernel refused a hole that read both
facts with LUS9002. Conversion in the core now keeps, for one run, the
pairs of shared calls it found different, while no solution changes; the
kernel keeps what it found of each pair of calls, for one outermost `conv`,
an `Equal` only where it found no equality of levels. The check of the
library: unfoldings 13,382,054 to 13,382,052, peak 400 to 403 MB.


## 99. What was kept of a hypothesis is written with a name given since

Fixed in `f3a0be3a6`; the test is the build case `union`, which stopped on
the assertion of `hypotheses.rs:433` in the checked build. What a hole reads
of the paths from a local is kept for later holes. The check that compares
it with a new read made that read with names on, so a value named since the
read was written as the name in one and in full in the other. The new read
writes every value out, and a read that wrote a name given after the local
is no longer kept.

## 63. A mend decided a proof the program named

Fixed, with `a_mend_keeps_the_proof_its_shell_names` and the fail tests
`a_mend_decides_again_a_proof_whose_field_was_written` and
`a_mend_keeps_no_proof_of_a_content_that_changed`. Found on evented's read
whose buffer is lent in place: the record a mend builds decided `whole:
Eq(nat(size), n)` before it asked the shell, so the content had another
proof than `sized`, and a content that named `sized` was refused (LUS2001,
LUS3002). A proposition of the constructor whose type at the content of the
shell is its type now is the shell's (lang.md 2.10). The kernel refuses a
hand-built mend that keeps the shell's proof after the field its type names
was written (`a_mend_keeps_the_proof_of_its_shell_only_where_the_type_is_the_same`).
`channel.core` names `held.size` and `held.small` where it named `_`.

## 64. What was kept of a hypothesis is not what the scope holds (hypotheses.rs:1010)

Fixed, with `a_fact_kept_before_its_width_is_known`. Found by #616 on
`any_ended` of `driver.lus` with its `live_word` line left out and
`sub_wrap(a = 0, b = 1)` in place of `not`/`or`. The width of that call is
an unknown until a later argument fixes it at `u64`. The length proof of a
left-out `cells` read the fact `same` before that, and it was kept naming
`pow2(bits(?w))`. A later read computed `2^64`, and the checked build
stopped on its assertion. A read of a fact that names an unknown is not
kept, as a hole already keeps no read of a type that holds one. The counts
of `driver.lus` do not grow: hypotheses read 6,116 to 6,113.

## 65. A token named after a write shows its old content

Fixed, with `a_token_named_after_a_write_has_its_type_before_it`. After
`mut op.tag = t;`, `(access)` gave LUS2001 with `found: Access(op, asked)`,
as if the write had not happened. The name still has the type the token had
before the cut, and the access the mend gives is found with the name left
out. The mismatch now notes where the token went and to leave the name out.
The program is refused as before.

## 66. LUS3002 on a mend writes two equal contents

Fixed, with `a_content_that_differs_in_an_erased_field_names_it`. A message
writes no erased field, so two contents that differ only in one were
written the same. The error now names the field and what each side has.

## 67. Open proposal: two proofs of one fact are the same value

Not done; a proposal for a later round. It changes conversion in the
kernel.

The case is `a_content_that_differs_in_an_erased_field_names_it` (elab
fail, LUS3002). After a lend, the mend of `op` keeps `sized`, the proof of
`whole: Eq(nat(size), n)` its shell holds. `Laid` asks the cell to hold the
same read with `whole = again`, another proof of the same fact. The checker
refuses it: `again` and `sized` are two variables, and conversion compares
them as values. The program cannot do better than name the proof the shell
holds, which it often cannot reach.

The rule proposed: two values of one type that is a proposition are equal
by conversion, whatever they are. lang.md calls a proposition an inductive
type whose values are proofs, and a proof is erased. Nothing that runs
reads which proof stands, and no type can tell two proofs of one fact
apart except by naming them, which is what this refuses. The 2.10 rule
that a mend keeps the shell's proof of a proposition is then a special
case, and the LUS3002 above is accepted.

The precedent is Lean 4, whose kernel has definitional proof irrelevance:
any two proofs of a `Prop` are definitionally equal. Coq has the same for
`SProp`, its sort of strict propositions. What to settle first:

- Which types are propositions for conversion. 2.3 decides a proposition
  of a call by its binder; conversion needs it of a type alone. `Nat` is of
  class `0` and is data, so class `0` is not enough. Lean uses the sort of
  the type; here it would be a flag on the declared type, checked by the
  kernel from lang.md.
- Its cost in conversion: one look at the type of each side before the
  values are compared, where the type is known.
- What it does to normalization and to transitivity of conversion. Lean's
  definitional equality is not transitive in some corner cases of proof
  irrelevance with subsingleton elimination, and Abel and Coquand showed
  that proof-irrelevant equality with an impredicative sort fails to
  normalize. Luminus has no impredicative sort, but its elimination of
  propositions has to be checked against both.

## 68. Not reproduced: LUS9003 on a match on an address after a change to locals

Not fixed. Found by the 2.10 work. A `match` on an address right after a
statement that changed locals stops the checker: `x = cell.m; match
cell.ref {…}`, or `k: u64 = match at {…}`. Core `usage::unused_on_path`
finds the token already used. The original compiler fails the same way,
with an access as with a shell.

## 69. Not reproduced: LUS7001 on a match through a shell at a known constructor

Not fixed. A `match` through `Shell(p, .Init(.A(5, 6)))` is accepted by the
checker and refused by the kernel when its branches hand back a mended
access. The motive names the scrutinee, and the branch that cannot happen,
`.B`, gives an access at `.A(5, 6)`. Not checked: an access whose content
is a constructor. `main` of build `a_family_names_a_field_of_a_variant_in_a_cell`
is written around it.

Neither reproduces on the checker of `62c840cf8`, and the programs that
found them are gone. `k: u64 = match at {…}` on an address gives LUS4023
(the access does not leave the branch); a shell at `.A(5, 6)` given
`lent(at, .A(5, 6))` gives LUS4018 in the branch `.B`, and on a local cell
known at `.A` the field of `.B` is LUS2011. None is LUS9003 or LUS7001.

## 70. Fixed: a stale snapshot

`check/fail/a_view_of_a_cell_whose_content_is_gone` quoted lines 46 and 52;
the file gives 45 and 50. Blessed again.

## 62. A task cannot prove it runs on the thread of a `.Local` channel

Open; the channel local to one thread waits on it. A step gets a new
`thread#` binder at each resume, and a state keeps no thread (the binders
`machine.rs` gives a step). So after an `await` a body cannot prove that it
runs on the thread a `.Local(t)` invariant names, and a channel whose cells
sit under one cannot be used across an `await`: the second `check` below is
refused with LUS3002, "this hole has to prove `t0` equal to `thread#`"; the
first passes. A spawned child has the same gap at its first step: nothing in
`.Spawn` says it starts on the spawner's thread (rationale 4.11, "A spawn
carries the whole `Seen`", rejected the `.Local` invariant of the spawner for
that reason).

What it needs, agreed for when the task contract is next changed:

- each step is given `Eq(thread#, home)`, `home` the thread of the task's
  first step. It is sound on every driver: a parked task is stepped again on
  the thread that parked it, since its answer and its parked state sit in
  `.Local(thread)` invariants;
- a local end that may reach another thread is refused by the checker, not at
  run time. A spawning body names no driver, so where it is known that a
  child starts on the spawner's thread has to be found first: for instance
  the driver's record says whether its tasks stay on the spawner's thread, as
  a key that a body which hands a local end to a child takes. The options and
  the choice go in rationale 4.11 before the code.

```lus
(Event, Host, Exited, exit, open_heap, close_heap) = std.effects;
(ThreadId, Bound, Mask) = std.invariant;
(TaskCell) = std.driver;
(evented) = std.evented;
memory = std.memory;
driver = std.driver;

here = function (thread: ThreadId, bound: Bound, mask: Mask(thread, bound)) -> (t: ThreadId, same: Eq(t, thread), mask) {
    (t = thread, same = .Refl)
};

check = function (t: ThreadId, thread: ThreadId, bound: Bound, runs: Eq(t, thread), mask: Mask(thread, bound)) -> (mask) { };

start = async function () -> u64 {
    (t = t0) = here();
    check(t = t0);
    .Yield = driver.yield_now().await;
    check(t = t0);
    0
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = here)) = driver.open(D = evented).made else { .None { .Error(reason = exit(status = 1)) } };
    .Some(value = (at = cell)) = memory.alloc(T = TaskCell(start, .Args)).made else {
        .None { .Error(reason = exit(status = 1)) }
    };
    .Ok(value = (rt = after)) = driver.block_on(fut = start(), at = cell, rt = here, D = evented) else {
        .Error(reason) { .Error(reason) }
    };
    memory.free(at = cell);
    driver.close(rt = after, D = evented);
    close_heap();
    .Ok(value = { })
};
```

## 71. The walk for LUS5003 was exponential in decided holes

Fixed in `6e835eec3`. `ends::walk` read a shared term once for each path to
it, and a decided hole repeats the hypotheses of the holes before it
(`1afdf9752` made the walk read them), so
`elab_tokens_arrays::a_read_over_eight_writes_at_undecided_indices_is_split_eight_times`
did not end in 20 minutes. The walk keeps the terms it read: a hit ends the
whole walk, so a term met again had no hit. The test takes 10 s. Found by
sampling the stack with gdb.

## 72. Three tests of `lus_core` behind its rules

Fixed in `6e835eec3`. `positivity::rule_7_self_in_a_branch_of_a_stuck_match_fails`
and `positivity::a_bad_occurrence_that_needs_a_second_unfolding_is_found`
expected "stuck" where `824096964` reads a stuck `match` branch by branch
(lang.md 2.4): the reasons are "to the left of an arrow" and "a `match` that
one of its own branches reaches again".
`decided::a_decided_hole_that_holds_a_spinner_in_its_goal_still_ends`
expected a decided hole to mention nothing, where `1afdf9752` has it mention
what its goal mentions (lang.md 3.1).

## 73. A global held bare named a field of a tuple that makes its type

Fixed in `b76779264`. lang.md 2.13 names a bare field by the local it is;
the elaborator took any name, so `(one, one)` with `one` a global made
`(one: Nat, one'1: Nat)`. Three tests of `lus_elab` still expected LUS2002
for named fields, from before `d4c13a068`; they now expect the type.

## 74. Eight token snapshots of `lus_elab` behind the elaborator

Re-blessed in the commit after `b76779264`: `elab_tokens_arrays` (3),
`elab_tokens_cases` (3), `elab_tokens_records` (2). The core differs by
`mend_same`/`updated_alike` for `cong` (`82535360e`), `u64` printed by its
name, fewer `apart` steps and renumbered binders; both checks accept each
program. They failed at `bf74acd0f` already.

## 75. Valid read a former nested in itself as a type that holds itself

Fixed in `18096b0e2`. `Option(Option(u8))` was refused as a layout not
known; a former met again is another instance where that instance has a
layout. `check/erased.txt` was also stale (`mend_same`, `updated_alike`),
re-blessed in `c0e2c4804`.

## 76. Fixed: the checker and the backend lay out a record with a `Result` apart

Fixed in `b62d3dd9b`, a rule change of lang.md 5. The bound was
`Le(nat(filled), nat(size))`: the backend read it as declared, no numeral,
and the kernel read the type the lowering quoted at `size = 16`. Read where
a tuple type is written, two terms conversion makes one got two layouts,
`Option(R(16))` 16 bytes and `Option(L)` 8, so `cong` proved `Eq(16, 8)`.
Proofs now narrow the fields of a named `type` only. Test:
`build/a_tuple_with_a_proof_is_laid_out_alike_at_every_term_of_its_type`.
The eight snapshots below are blessed. Found on `feat/sum-niches` at e12a0325f alone, before any other
change: `a_group_handler_takes_the_open_of_its_connection_on_evented` stops
with LUS9003, "the checker and the backend give a type two layouts", at
`(filled: usize, result: Result((line: usize, within: Le(nat(line),
nat(filled))), io.Short), below: Le(nat(filled), 16), after: 0 Array(u8,
16), full: Filled(after), open: system.Open(..), access: memory.Access(..))`
(main.lus:298). The `Result` holds a record whose second field is a proof,
so the niche shape and the narrow tag are where to look. The same error
stops seven more programs, each at a record that holds a `Result` or a
`Le` with a token beside it: `a_line_read_and_written_back_by_one_async_function`,
`a_loop_hands_its_token_on_through_each_wait`,
`a_loop_echoes_through_read_exact_and_write_all`,
`a_proof_left_out_among_a_childs_arguments`,
`an_echo_server_and_client_on_the_inline_driver`,
`an_echo_server_in_two_seats_on_evented` and `_on_ring`. Their `.rir`
snapshots are not blessed.

## 77. Fixed: `evented` never woke a descriptor numbered 4,096 or more

Fixed: `evented` keeps no table of descriptors. A descriptor's
registration has the key of the task that waits on it and that task's
side, and the poller gives the key back with the event. A request takes
the descriptor's `Open`, so one task waits on a descriptor at a time. The
poller's externs pass the key already. The 10,000-connection run of `parked` on
`evented` ends with every read (benchmarks.md, parked). The refusal with
`TooManyOpenFiles` of the commit before is gone.
What it was: The watch table of `evented` was 8,192 words, two for each
descriptor (`watch_words`), and `set_at` wrote nothing past its end. A
task that waited on a descriptor numbered 4,096 or more was never woken: a
server with 10,000 connections hung once its descriptors passed 4,095.

## 78. Fixed: a mend answers a token of the record by its type alone

Fixed: the shell names the tokens its cut gave out whose type is not all
there is of them (`Shell(.., taken)`, `taken` a chain of `memory.Gave`),
and the mend takes a token as the one the content of the shell holds only
where it is that one, by conversion, or where its type fixes it: an
`extern` former with no `tracked Type` argument, a declared type of one
constructor with no field, or a tuple of such types (lang.md 2.10). Any
other token of the type holds what it is: the mend at part 1 gives the
content that names it, and the mend below part 1 refuses it. Core and
kernel each check it; their term tests take the swap of a token of two
values, a stale token of an earlier cut, and a token of a type a parameter
fills in. In std, `Rest` of `vec.lus` names the allocator's token in its
shell, and a waiting `Join` and `JoinNext` lie with the token their look
gave back (`driver.JoinLaid`, `driver.JoinNextLaid`).
What it was: Not fixed then. lang.md 2.10 gives back the content of the shell where each
field holds what it has there, and a `tracked` field is answered by a
token of the type the shell gives it, not by the token the shell names.
Core and kernel check a token piece of a mend by its type. A tracked type
may have two values of one type that hold different things:
`driver.Answer(.Read(..), w, f)` is `.Pending`, which holds a `Tickets(w)`,
or `.Read`, which holds the access to the mail and a `Tickets(f)`. A
program could cut a cell that holds `.Read`, take its access out by a
`match`, build a `.Pending` of the same type, mend, and take the access
out again. std leans on the rule as it stands: the mends of `Join` and
`JoinNext` in `evented` and `ring` give a token of the type (`back`) for
the one the shell names (`now.held`), and `vec`, `arc` and both drivers
mend after a call gave the token back. A check of the value in core and
kernel, where the type has more than one value, refuses 14 places of std.

## 79. Fixed: a stale wake answers a connect or a readiness on `evented`

Fixed: the key of a registration holds the descriptor in its high half and
the seat's mark the descriptor the seat waits on (`root_group` for the
root), and `wake_polled` wakes only where the two meet. A connect woken
writable asks `system.connected` (`getpeername`) and waits again on
`.NotConnected`. Reads, writes and accepts already waited again on
`.WouldBlock`, so no test of them fails before.
What it was: It was there with the watch table too. A registration keeps the
key of the last task that waited on the descriptor. Where that task now
waits on a connect of another descriptor, a change of the first wakes it
with `writable` in its bits, and the retry of `.Connect` reads
`pending_error`, which is 0 for a socket still connecting: the connect is
answered `.Ok` before it is made. A `.Ready` is answered the same way for
the wrong descriptor. A read, a write and an accept are called again and
wait again, so they are safe. A fix: a connect that wakes asks the socket
whether it is connected (`getpeername`, as tokio's `connect` does) and
waits again where it is not; a readiness counts as a hint, as mio says of
its events.

## 100. A ghost constant that names a machine is taken to run

Open, an over-refusal of the rule of 46. The table of what may not end
counts every field of a record a definition mentions when the definition
runs by its type, and only the fields code that has to end may call when it
is erased or tracked by its type (lang.md 2.8). The core reads the kind off
the type alone (`lus_core::check::erased::runs_by_type`), so a constant
written `0`, `0 g: T = f(F)` with `F` a machine whose step may not end and
`T` of class `*`, is read as one that runs: its entry is true, and every
erased mention of `g` is LUS5003. Nothing of `g` runs, and 2.8 says the
machine stands there as any value does. The kernel reads the same entry
(`marks.rs` keeps such a constant erased only where it ends), so both agree
and the program is refused. The fix reads the mark written on the
definition with its type.

## 101. What holds the peak of `lus check std/driver.lus`

Open; measured, not changed. On `fcb6478f`, `lus check std/driver.lus`
peaks at 169 MB resident. dhat (`--features heap-profile`) puts the peak
of the heap at 145 MB in 532,000 blocks, near the end of the run, while
the kernel checks the module again (`check_as_left`). By what made each
live block:

- 45 MB of core values the evaluator built and something still holds:
  `Spine::push` 12.6 MB, `match_value` 12.3 MB, `eval_list` 8.0 MB,
  `Lazy::new` 3.9 MB, `global_value` 3.4 MB, `Long::run` 2.1 MB. The
  stacks of 31 MB of them end inside `lus_core::eval` within dhat's depth,
  so their owner is not read off them: the memo of a global's value, or
  the solutions of metas, are the likely holders.
- 30 MB of the term store: `TermStore::add` 15.0 MB in 8 blocks,
  `add_terms` 4.2 MB, `add_telescope` 2.6 MB, and the copy the kernel
  checks, `StoreCopy::apply` 7.5 MB. Each is one vector grown by doubling,
  so up to half of each is capacity not used.
- 18 MB of metas: `MetaStore::fresh_in` is one vector of 13.1 MB, and
  `push_scope` 4.7 MB. `MetaStore::release` empties the scope of a meta
  of a finished definition but keeps its entry and its solution, so the
  vector grows with the module, not with one definition.
- 15 MB of the kernel: its facts, values and level graph.
- The rest under 5 MB each: the elaborator's scopes (`Ctx::scope` 4.5
  MB), the token walk (3.9 MB), the parse (3.4 MB), origins (3.3 MB).

So no single definition holds it: the module's store, its metas and the
values evaluated from them all live to the end, and the kernel's copy and
its own values come on top. What would lower it: shrink the vectors to
fit before the kernel runs, drop the entries of released metas whose
solution no later term names, and drop the memo of values after each
definition.

## 102. Reading `op.step` after `take_seat`, not reproduced

Closed as not reproduced. Found while evented parked a task with its
request in the mail, beside the LUS9002 on `box.want.bound` (fixed with
`a_read_past_a_candidate_whose_question_meets_a_limit`), and kept with no
case. `early_cell = op.cell; early = op.step;` right after `take_seat` in
`perform`'s `.Spawn` branch checks at 53397de9, with and without that fix
and the fix of the index of the scope.
