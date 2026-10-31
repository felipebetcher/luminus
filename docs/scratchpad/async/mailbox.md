# The request and the reply in the task's mail (draft for lang.md 4.11)

Status: draft. It goes into `lang.md` 4.11 and `rationale.md` 4.11 with the
code that implements it. It depends on the rule of section 5 that a sum
written to memory writes its tag and its constructor's fields and no other
byte (#613).

## Rule

A task's `mail` is one cell of `Mail`:

```
pub Mail = type {
    pub Asked(want: Request),
    pub Replied(want: 0 Request, reply: Reply(want)),
};
pub TaskCell = type (F: Machine, args: 0 F.Args) {
    pub TaskCell(header: Header, mail: Mail, result: F.Output(args), frame: Frame(F.State(args), F.Slots(args))),
};
```

A step that waits writes its request into the mail and hands up no request
by value. The driver reads the request where it lies (a match on the
mail's address, section 2.6), takes out the tokens the operation needs, and
writes its reply over it. The step reads the reply where it lies. A child
awaited in place is given its parent's mail, so a parent passes up its
child's request as it lies, with nothing copied.

The root of `block_on` has the mail of its `TaskCell`, as a spawned task
does.

## The contract of `step`

`step` takes the mail's address, `mail: Ref(Mail)`, beside `at` and `out`.
The mail's access comes in through what woke the step and goes out through
what it hands up:

```
pub Wake = type (mail: Ref(Mail), asked: Option(Request)) {
    pub Start(none: Eq(asked, .None), empty: Access(mail, .Uninit)),
    pub Replied(
        want: 0 Request,
        reply: 0 Reply(want),
        same: Eq(asked, .Some(value = want)),
        access: Access(mail, .Init(.Replied(want, reply))),
    ),
};
pub Step = type (mail: Ref(Mail)) {
    pub Done(empty: Access(mail, .Uninit)),
    pub Wait(want: 0 Request, access: Access(mail, .Init(.Asked(want)))),
    pub WaitShielded(want: 0 Request, access: Access(mail, .Init(.Asked(want)))),
};
```

At run time `Wake` and `Step` are a tag each: every token and every request
is erased. `After` at `.Wait(want)` is `Own` at `after` with
`Eq(F.Awaiting(args, after), .Some(value = want))`, as today.

The lowering of the step (section 2.5):
- An `await` of a request writes `.Asked(want = <request>)` into the mail
  and gives `.Wait` with the access.
- At the resume it reads the reply in place, through the mail's address,
  and moves out of it only what the code after the `await` takes.
- An `await` of a child passes the parent's `mail` and its access to the
  child's step. The child's `.Wait` is the parent's `.Wait`, with the same
  access.

## The driver

- `Stepped.Asked` carries the mail's address, the access at `.Asked(want)`,
  the answer's invariant and what the step keeps.
- `Letter` and the `Answer`'s letter become the mail at `.Replied`.
- `begin`/`try_now` match the request through the mail's address.
- A request that waits stays in the mail. The sleeper keeps no copy of it,
  only what the wait adds: its bound and its parked state. A parked seat
  keeps its tag.

## Cost, measured and expected

- Today a yield's step stores the 96-byte `Stepped` through its result
  pointer: the request's 7 words, mostly zeros, and the rest. The driver
  copies it again.
- With the rule of section 5, a yield writes its tag and its bound into the
  mail (3 words) and hands up a tag.
- A park today moves the whole `Tried`/`Parked`/`Option(Sleeper)` by value,
  about 1,340 instructions per park on prodcons (evented). With the request
  in the mail, a park writes its seat's tag and its bound.

## Rejected

- The request by value in `Stepped`, today's: a yield pays the size of a
  read.
- The request copied once into the mail by `stepped_from`: the step still
  builds it by value, and the copy remains.
- A separate request cell and reply cell: two cells per task; the reply
  never coexists with the request.
- `Mail(F)` sized by the machine's requests: it saves memory per task, not
  instructions; later (item 5).
