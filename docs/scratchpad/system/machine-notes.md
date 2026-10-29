# Async functions: what is still open

The rules of async functions are in `lang.md` 2.1, 2.5, 3.1 ("When"), 4.11
and section 8, with their reasons in `rationale.md`. What follows is what is
not done, not decided, or found and not fixed.

## Not done

- **A future given as a value.** A future is awaited where the call that
  builds it is written, `child(args).await`; one held in a variable or a
  parameter is read as a request.
- **No failing case of LUS2044.** A try reached another error first: a
  token moved out of `root` into a local is not found again by the search
  (LUS4018).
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

- **A future that holds an array, bound to a name**, `fut = f(...)` then
  `driver.spawn(fut, ...)`: the cell holds the future's value as a tuple
  (step function, arguments). `9a77a0d4` (#522) makes such a tuple in hand
  (2.10), and the checker accepts it; the kernel then refuses `lend` with
  "the universe levels form a cycle", from the binding's type
  `1 Future(largest_later, (...))`. With #522. Given where it is made, the
  future spawns.
- **A token's value is not kept.** The equation of the parameters to the
  arguments leaves tokens out: a token in scope is placed and given back
  under a new name. A type of a kept parameter that names a token
  parameter would fail.
- **The meet defect** (with #522): a block with an exit, where the tail path
  calls a function that gives a token back and the exit does not, is
  LUS4023, though 2.6 asks the exit for a token of that type. It also stops
  any async body with an exit before an `await`, in the plain function.
- **Layout.** The kernel refuses a layout to a type of several constructors
  over a parameter that names a variable; the core decides some of these.
  The rule should be stated in 2.10 and the two checkers brought to one
  reading.
