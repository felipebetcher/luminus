# Probes of async functions at 791ef0b8 (lus check --root std=std FILE)

Each block is a whole file. Observed result under the heading. Common header of h*, i*, j*, k*, m*: imports std.effects, std.system Duration, driver = std.driver, `short`, a child (`leaf`, `leaf0` or `pair`) and an empty `main`.

## g1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
(Machine, Future) = std.driver;
driver = std.driver;

short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);

leaf = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    2
};

// A: await a future that arrives as a parameter, of a known machine.
takes = async function (fut: Future(leaf, .Args)) -> u64 {
    fut.await
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    .Ok(value = { })
};
```

## g2
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
(Machine, Future) = std.driver;
driver = std.driver;

short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);

leaf = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    2
};

// B: generic over the machine: F is const.
twice = async function (F: const Machine, a: F.Args) -> u64 {
    2
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    .Ok(value = { })
};
```

## g4
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;

short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);

leaf = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    2
};

in_loop = async function -> u64 {
    loop (i: u64 = 0, ran: List(Event) = .Nil, host: Host(append(ran, done))) {
        .Yes = i < 3 else { .No { i } };
        x = leaf().await;
        self(i = i + 1)
    }
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    .Ok(value = { })
};
```

## h5
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf = async function (n: u64) -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    n
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a5 = async function (n: u64) -> u64 { match n < 100 { .Yes { leaf(n).await } .No { 0 } } };
```

## i2
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf = async function (n: u64) -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    n
};
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a2 = async function -> u64 { leaf0().await };
```

## i7
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf = async function (n: u64) -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    n
};
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a7 = async function -> u64 { loop (i: u64 = 0, ran: List(Event) = .Nil, host: Host(append(ran, done))) { .Yes = i < 3 else { .No { i } }; x = leaf0().await; self(i = i + 1) } };
```

## j1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf = async function (n: u64) -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    n
};
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a1 = async function -> u64 { a = leaf(n = 5).await; a };
```

## j5
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf = async function (n: u64) -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    n
};
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a5 = async function -> u64 { leaf0().await };
```

## k1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
pair = async function -> (a: u64, b: u64) {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    (a = 1, b = 2)
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a1 = async function -> u64 { x = pair().await.a; x };
```

## k2
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
pair = async function -> (a: u64, b: u64) {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    (a = 1, b = 2)
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a2 = async function -> u64 { x = pair().await; x.a };
```

## k3
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
pair = async function -> (a: u64, b: u64) {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    (a = 1, b = 2)
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a3 = async function -> u64 { (a = x) = pair().await; x };
```

## m1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a1 = async function -> u64 { match leaf0().await == 4 { .Yes { 1 } .No { 0 } } };
```

## m2
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
leaf0 = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    4
};
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

a2 = async function -> u64 { match driver.sleep(duration = short).await { .One(answer = .Sleep(result = r)) { 1 } } };
```

## Observed results

- g1 `fut.await` on a parameter of type `Future(leaf, .Args)`: LUS2043 with the generic text.
- (t1) `f = naps(); f.await`: eight identical LUS2044 "a token held in a field of `f` lives across this `await`", for one await.
- g2 an async function with `F: const Machine`: LUS2006 (universe levels form a cycle: Machine, twice#Args, twice), then LUS2013, LUS2018, LUS2020, LUS2024, LUS4028: 13 diagnostics for one cause, and 13 `not checked:` lines.
- g4, i7 a child awaited inside a `loop`: LUS2020 ("`f#1` comes before `fs#0`"), LUS2024 (`.Unit` where `in_loop#Held` has no constructors), LUS2001 (`Ref(Slot(leaf, Later#, a#0, leaf.start(...)))` against `Ref(Slot(leaf, Later#))`). A request awaited in a loop works (tests/build/a_task_sleeps_in_a_loop).
- h5, j1, j3 a child with a parameter, `leaf(n = 5).await` inside a body: LUS9003 "an error inside the compiler: a function got the wrong number of arguments". A child with no parameters works.
- i2, j5 a body that is only `leaf0().await`: LUS2043. With a binding first (`a = leaf0().await; a`) it works.
- k1 `pair().await.a`: LUS2043. rationale.md 2.5 gives `f().await.x` as the reason `await` is postfix.
- m1 `match leaf0().await == 4 {...}` and m2 `match driver.sleep(...).await {...}`: LUS2043.
- k2, k3, k5 a child whose result type is not the parent's (`pair` gives a tuple, the parent gives `u64`): LUS2001 `Ref(a2#Output(args#))` against `Ref(pair#Output(a#0))`. Every build test has a child and a parent of one result type.
- Sizes (lus build --emit-ir, the `malloc` of `TaskCell`): leaf 32, a 3-u64 task 56, parent of one leaf 64, parent of two sequential leaves 96, parent of a leaf and that parent 128, parent of that and the 96 one 256.

## n1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

ident = async function (T: 1 Type, x: T) -> T { .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await; x };
```

## n2
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;
short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { .Ok(value = { }) };

ident = async function (T: * Type, x: T) -> T { .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await; x };
```

## t1
```
(Event, Host, Blocking, Exited, exit, puts) = std.effects;
(Duration) = std.system;
driver = std.driver;

short: Duration = .Duration(seconds = 0, nanoseconds = 1000000);

naps = async function -> u64 {
    .One(answer = .Sleep(result = slept)) = driver.sleep(duration = short).await;
    2
};

passes = async function -> u64 {
    f = naps();
    f.await
};

twice = async function -> u64 {
    a = naps().await;
    b = naps().await;
    a + b
};

in_a_branch = async function (flag: bool) -> u64 {
    match flag {
        .True { naps().await }
        .False { 1 }
    }
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    .Ok(value = { })
};
```

- n1, n2 an async function with `T: 1 Type` or `T: * Type`: LUS2006 (universe cycle), LUS4028, LUS4005. A monomorphic async function with a value parameter (n3) checks.
