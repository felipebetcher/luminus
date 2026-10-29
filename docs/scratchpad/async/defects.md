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

## 8. The cell of an `alloca` of one cell is not reached by `x[0].ref`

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

## 9. A loop with a `Host` state at the end of an async body that holds an array loses the `Host`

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

## 10. The core accepted two parts of a machine that the kernel refused

While the step learned to keep a local's cell in the frame, two parts the checker wrote were accepted by `lus_core` and refused by the kernel with LUS7001: `name#Kids` and then `name#Asks` of an async function that spawns into an `alloca` of one `TaskCell(child, (n))`. In both, a type named the parameter `n` by the state's field in one place and by the argument `args#.n` in another, with no equation between the two in scope. The kernel is right (lang.md 3.4): the two are different variables. The parts are now written with one name for each, so the shipped compiler does not reach it; the core's acceptance of such a term is the defect, and it shows when a part mixes the two names.

## Left on the driver

- `inline` performs `Notify` with no deadline: `wait_bell` waits until the bell rings, whatever the request's bound.
- The `Output` of a machine is a `Type`, so a task cannot hand tokens back in its result. A task that allocates the cell of a task it spawns opens a Heap of its own from its Host, and frees the cell before it ends.
- A task an async function spawns is typed by the `.Spawn` reply at the reply's own `Done`, which only the equation of the reply's index ties to the cell. A state keeps no such equation, so the body calls `driver.spawned(at, task)` to hold it at `Task(at)` before an `await`. Keeping the reply's index equation in the state would remove that call.
