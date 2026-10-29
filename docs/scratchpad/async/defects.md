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
