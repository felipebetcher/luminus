# Async functions: what is still open

The rules of async functions are in `lang.md` 2.1, 2.5, 3.1 ("When"), 4.11
and section 8, with their reasons in `rationale.md`. What follows is what is
not done, not decided, or found and not fixed.

## Not done

- **A value used once across an `await`, in a loop or not.** The state of a
  task is copyable today: the generated `name#Asks` binds `state` in a `0
  function`, so a class-`1` state is LUS2018 ("`state` is of class `1` in a
  `0 function`"), as `StepOf` and `Machine` bind it generically; and the step
  reads the state by a copy and writes over it, so a class-`1` state is
  LUS4006 ("a cell that cannot die: `at#.state`"). A probe: `Ticket = 1 type
  { Ticket(n: u64) }` as a loop state taken apart after an `await` at each
  turn. A token cannot come in from outside either: a parameter that holds
  one fails the parts (below). What it would take: the step moves the state
  out of its cell and writes it back at each stop; the binders of the state
  in `Asks`, `StepOf` and `Machine` erased. Then a loop state used once is
  carried by the loop written at the resume as any state is: it starts from
  the field that keeps it.
- **A future given as a value.** A future is awaited where the call that
  builds it is written, `child(args).await`; one held in a variable or a
  parameter is read as a request.
- **No failing case of LUS2044.** Two tries reached other errors first: a
  token moved out of `root` into a local is not found again by the search
  (LUS4018), and a token in a field of a tuple parameter read by name after
  the `await` is kept whole, and then the parts fail (below).
- **`Needs`** is `Unit` for every body: the body's `may` is `Block#(thread)`,
  opaque, so no body can use a `Blocking`.
- **Code size.** The statements after a `match` or an exit that holds an
  `await` are written again in each branch, and a loop is written again at
  each resume. A join state would avoid it.
- **Built trees are leaked** (`Box::leak`), one per async function and run,
  since the core's origins point into them for the life of the process.
- **Diagnostics** of a part point at the async function. A failed body lists
  each part as not checked.
- **Facts.** Only facts of numbers are kept: the forms 3.1 decides. In the
  countdown, which kept fact proves `next < left` in the resumed turn was not
  traced: `next` showed no value in the plain function, and the equation of
  `-` names the hidden result of the call, which is not kept.

## Found, not fixed

- **A token in a parameter.** `async function (at: Ref(u64), cell:
  Access(at, .Init(5))) -> ...`: the plain function checks, and the parts
  fail, "expected `name#Held(...)`, found a tuple" and "expected
  `name.Args`, found a tuple". The likely cause, not traced: `Args` holds a
  token, so it is not objective, which the `Machine` asks. A token parameter
  is refused, with no error of its own.
- **The meet defect** (with #522): a block with an exit, where the tail path
  calls a function that gives a token back and the exit does not, is
  LUS4023, though 2.6 asks the exit for a token of that type. It also stops
  any async body with an exit before an `await`, in the plain function.
- **The `0`-marked `Kids`** and **`move_out` of a whole cell of a
  some-type** (LUS9003): with #522.
- **The search and `apart`.** Where the result of a branch is a tuple of
  tokens that holds the parent's `slot` and the child's `cslot`, the search
  states `apart(slot, cslot)` in front of the statement and the merge of the
  branches hands the renamed `slot` back twice (LUS4001). The step states
  `memory.apart` in a statement of its own first.
- **Layout.** The kernel refuses a layout to a type of several constructors
  over a parameter that names a variable; the core decides some of these.
  The rule should be stated in 2.10 and the two checkers brought to one
  reading.
