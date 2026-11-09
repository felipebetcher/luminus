
impl<'a, 'r> Translation<'a, 'r> {
    fn new(cx: &Cx<'r>, levels: &'a mut LevelGraph, depth: Lvl) -> Translation<'a, 'r> {
        Translation {
            depth,
            builtins: *cx.signature().builtins(),
            named: Vec::new(),
            nodes: Vec::new(),
            atoms: Vec::new(),
            table: Table::default(),
            sources: Vec::new(),
            levels,
            marks: Vec::new(),
            by_identity: IdMap::default(),
        }
    }

    /// A reading that goes on from a kept one, which it takes. A reading
    /// at another depth is not taken, and nothing past `keep` hypotheses is.
    fn resume(
        cx: &Cx<'r>,
        levels: &'a mut LevelGraph,
        depth: Lvl,
        kept: &mut Kept<'r>,
        keep: usize,
    ) -> Translation<'a, 'r> {
        let mut run = Translation::new(cx, levels, depth);
        let mut kept = std::mem::take(kept);
        if kept.depth != Some(depth) {
            return run;
        }
        kept.truncate(keep);
        run.named = kept.named;
        run.nodes = kept.nodes;
        run.atoms = kept.atoms;
        run.table = kept.table;
        run.sources = kept.sources;
        run.marks = kept.marks;
        for at in 0..run.named.len() {
            run.know(at);
        }
        run
    }

    /// Enters the atom at `at` in [`Translation::by_identity`], where no
    /// atom before it holds its key.
    fn know(&mut self, at: usize) {
        let Some(named) = self.named.get(at) else {
            return;
        };
        if let Some(key) = identities(&named.args) {
            self.by_identity.entry((named.kind, key)).or_insert(at);
        }
    }

    /// The reading so far, to go on from.
    fn kept(&self) -> Kept<'r> {
        Kept {
            depth: Some(self.depth),
            named: self.named.clone(),
            nodes: self.nodes.clone(),
            atoms: self.atoms.clone(),
            sources: self.sources.clone(),
            table: self.table.clone(),
            marks: self.marks.clone(),
        }
    }

    /// The problem, with what each unknown stands for. The reading ends with
    /// the hypotheses it makes, the bound of each integer read, then what
    /// each rule and each part states; then it is written and folded.
    fn finish(mut self, cx: &mut Cx<'r>, given: usize) -> Result<Translated<'r>, CoreError> {
        let made = self.state_built_in(cx, given)?;
        for at in 0..self.atoms.len() {
            let defines = match self.atoms.get(at) {
                Some(Draft::Made { .. } | Draft::Term { sort: Sort::Part, .. }) => true,
                Some(Draft::Product(factors)) => factors
                    .first()
                    .is_some_and(|first| self.kind_of_unknown(*first) == Some(Kind::Part)),
                _ => false,
            };
            if defines {
                self.sources.push(Read {
                    from: From::Defines,
                    form: SourceForm::Defines(count(at)?),
                });
            }
        }
        let reading = Reading {
            nodes: self.nodes,
            atoms: self.atoms,
            sources: self.sources,
            table: self.table,
            folded: Folded::default(),
            given: count(given)?,
        };
        let place = reading.renumbered_none();
        let keep_atoms = vec![true; reading.atoms.len()];
        let keep_sources = vec![true; reading.sources.len()];
        let numbered = |at: u32| Some(at);
        let (atoms, sources) =
            reading.written(cx, (&keep_atoms, &keep_sources), &place, &numbered)?;
        let builtins = *cx.signature().builtins();
        let folded = fold(cx.store(), &builtins, &atoms, &sources).map_err(|_| CoreError::Malformed)?;
        let from = |source: &u32| match reading.sources.get(*source as usize).map(|read| read.from) {
            Some(From::Hypothesis(at)) => Some(at),
            _ => None,
        };
        let facts: Vec<Option<u32>> = folded.facts.iter().map(from).collect();
        let differ_from: Vec<Option<u32>> = folded.differ.iter().map(from).collect();
        let guarded_from: Vec<Option<u32>> = folded.guarded.iter().map(from).collect();
        let goal: Vec<u32> = folded
            .facts
            .iter()
            .enumerate()
            .filter(|(_, source)| {
                reading.sources.get(**source as usize).map(|read| read.from) == Some(From::Goal)
            })
            .map(|(at, _)| count(at))
            .collect::<Result<_, _>>()?;
        let mut unknowns = Vec::with_capacity(folded.problem.unknowns as usize);
        let mut kinds = Vec::with_capacity(folded.problem.unknowns as usize);
        for (at, named) in self.named.iter().enumerate() {
            let two = reading.unknowns_of(at) == 2;
            unknowns.push(named.value);
            kinds.push(named.kind);
            if two {
                unknowns.push(named.value);
                kinds.push(Kind::Below);
            }
        }
        let problem = folded.problem.clone();
        Ok(Translated {
            problem,
            unknowns,
            kinds,
            facts,
            differ_from,
            guarded_from,
            goal,
            made,
            reading: Reading { folded, ..reading },
        })
    }

    /// The kind of the atom an unknown is of.
    fn kind_of_unknown(&self, unknown: Unknown) -> Option<Kind> {
        let first = self.table.first();
        let at = first.partition_point(|start| *start <= unknown.0).checked_sub(1)?;
        self.named.get(at).map(|named| named.kind)
    }

    /// Reads every hypothesis of a goal form that is not read yet, up to
    /// the first `upto`, in the order of the scope.
    fn read_hypotheses(
        &mut self,
        cx: &mut Cx<'r>,
        hypotheses: &[(TermId, Value<'r>)],
        upto: usize,
    ) -> Result<(), CoreError> {
        let from = self.marks.len();
        for (at, (_, ty)) in hypotheses.iter().enumerate().take(upto).skip(from) {
            self.marks.push(Mark {
                named: self.named.len(),
                nodes: self.nodes.len(),
                sources: self.sources.len(),
            });
            Decisions::one(&cx.decisions().hypotheses_read);
            self.read_hypothesis(cx, ty, count(at)?)?;
        }
        Ok(())
    }

    /// Reads one hypothesis, of this number.
    fn read_hypothesis(&mut self, cx: &mut Cx<'r>, ty: &Value<'r>, at: u32) -> Result<(), CoreError> {
        let Some(read) = self.read_prop(cx, ty)? else {
            // A function type from one goal form to another is a guarded
            // fact (`lang.md` 3.1). A local of any other type says nothing
            // about numbers and is passed over.
            return self.read_guarded(cx, ty, at);
        };
        let form = self.prop_form(cx, &read)?;
        self.sources.push(Read {
            from: From::Hypothesis(at),
            form: SourceForm::Prop(form),
        });
        Ok(())
    }

    /// A hypothesis `function (g: G) -> R` as a guarded fact
    /// (`lang.md` 3.1): one parameter, `G` an order over `Natural` or `Integer`,
    /// `R` an order or an equation over `Natural` or `Integer` that does not mention
    /// `g`. Any other type states nothing.
    fn read_guarded(&mut self, cx: &mut Cx<'r>, ty: &Value<'r>, from: u32) -> Result<(), CoreError> {
        let Value::Pi(closure, _) = force_at(cx, *ty, 0)? else {
            return Ok(());
        };
        if cx.store().telescope_len(closure.telescope) != 1 {
            return Ok(());
        }
        let proof = [Value::var(self.depth)];
        let binders = open_telescope(cx, &closure, &proof, 0)?;
        let Some(guard) = binders.first().map(|binder| binder.ty) else {
            return Ok(());
        };
        let result = close_body(cx, &closure, &proof, 0)?;
        // The result is read under the parameter, and says nothing of it.
        let under = Lvl(self.depth.0.checked_add(1).ok_or(CoreError::TooDeep)?);
        let written = quote(cx, under, &result, QuoteMode::Folded)?;
        if variables_named(cx, written, under)?.contains(&0) {
            return Ok(());
        }
        let (Some(guard), Some(result)) =
            (self.read_prop(cx, &guard)?, self.read_prop(cx, &result)?)
        else {
            return Ok(());
        };
        if guard.nots != 0 || result.nots != 0 {
            return Ok(());
        }
        // Both are known to be of the integer sort before an atom is made:
        // a type that is no guarded fact makes none.
        if !matches!(
            guard.prop,
            Prop::Le(..) | Prop::Lt(..) | Prop::IntLe(..) | Prop::IntLt(..)
        ) || matches!(
            result.prop,
            Prop::PartLe(..) | Prop::PartLt(..) | Prop::PartEq(..)
        ) {
            return Ok(());
        }
        // The result names no parameter, so it is read where the guard is.
        let result = ReadProp {
            prop: match result.prop {
                Prop::Le(a, b) => Prop::Le(a, b),
                other => other,
            },
            nots: 0,
        };
        let guard = self.prop_form(cx, &guard)?;
        let result = self.prop_form(cx, &result)?;
        self.sources.push(Read {
            from: From::Hypothesis(from),
            form: SourceForm::Guarded(vec![guard], result),
        });
        Ok(())
    }

    /// The proposition a type states, or `None` when it is not of a goal form.
    /// Its head is read as [`goal_head`] reads it, before each step of
    /// computing it (`lang.md` 3.1).
    fn read_prop(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
    ) -> Result<Option<ReadProp<'r>>, CoreError> {
        // `Not(Not(P))` is read as `P`: every proposition read here is
        // decidable, so the two say the same (`lang.md` 3.1). The reading
        // writes each `Not`, so that it converts with its source.
        let mut nots = 0u32;
        let mut inner = goal_head(cx, ty)?;
        for _ in 0..MAX_DEPTH {
            let GoalHead::Not(only) = inner else {
                break;
            };
            nots += 1;
            inner = goal_head(cx, &only)?;
        }
        let prop = match inner {
            GoalHead::Order(order, left, right) => match order {
                Order::NaturalLessOrEqual => Prop::Le(left, right),
                Order::NaturalLess => Prop::Lt(left, right),
                Order::IntegerLessOrEqual => Prop::IntLe(left, right),
                Order::IntegerLess => Prop::IntLt(left, right),
                Order::PartLessOrEqual => Prop::PartLe(left, right),
                Order::PartLess => Prop::PartLt(left, right),
            },
            GoalHead::Computed(Value::TypeCon(id, args, ..))
                if self.builtins.type_con(Known::PreludeEqual) == Some(id) =>
            {
                let [ty, left, right] = args.as_ref() else {
                    return Ok(None);
                };
                let (left, right) = (*left, *right);
                if is_nat(cx, &self.builtins, ty)? {
                    Prop::Eq(left, right)
                } else if is_int(cx, &self.builtins, ty)? {
                    Prop::IntEq(left, right)
                } else if is_part(cx, &self.builtins, ty)? {
                    Prop::PartEq(left, right)
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(ReadProp { prop, nots }))
    }

    /// The reading of a proposition: its head on the readings of its two
    /// sides, the left one read first, inside each `Not` the source wrote.
    fn prop_form(&mut self, cx: &mut Cx<'r>, read: &ReadProp<'r>) -> Result<u32, CoreError> {
        let order = |known: Known, this: &Self| this.builtins.global(known).ok_or(CoreError::Malformed);
        let mut node = match &read.prop {
            Prop::Le(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                let head = order(Known::PreludeNaturalLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::Lt(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                let head = order(Known::PreludeNaturalLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::IntLe(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                let head = order(Known::PreludeIntegerLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::IntLt(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                let head = order(Known::PreludeIntegerLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::PartLe(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                let head = order(Known::MemoryPartLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::PartLt(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                let head = order(Known::MemoryPartLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::Eq(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                self.node(Node::Equal(Sort::Natural, a, b))
            }
            Prop::IntEq(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                self.node(Node::Equal(Sort::Integer, a, b))
            }
            Prop::PartEq(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                self.node(Node::Equal(Sort::Part, a, b))
            }
        };
        let not = self.builtins.global(Known::PreludeNot).ok_or(CoreError::Malformed)?;
        for _ in 0..read.nots {
            node = self.node(Node::Global(not, vec![node]));
        }
        Ok(node)
    }

    /// Adds a node and gives its number.
    fn node(&mut self, node: Node) -> u32 {
        let at = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(node);
        at
    }

    /// A call of a global the table names, as a node.
    fn call(&mut self, known: Known, args: Vec<u32>) -> Result<u32, CoreError> {
        let head = self.builtins.global(known).ok_or(CoreError::Malformed)?;
        Ok(self.node(Node::Global(head, args)))
    }

    /// A constructor the table names, as a node.
    fn ctor(&mut self, known: Known, args: Vec<u32>) -> Result<u32, CoreError> {
        let head = self.builtins.ctor(known).ok_or(CoreError::Malformed)?;
        Ok(self.node(Node::Ctor(head, args)))
    }

    /// A closed number, as a node.
    fn nat(&mut self, number: BigUint) -> u32 {
        self.node(Node::Nat(number))
    }

    /// A closed integer, as a node: `.NonNegative(n)` or `.Negative(p)`.
    fn int(&mut self, number: &BigInt) -> Result<u32, CoreError> {
        if *number >= BigInt::ZERO {
            let n = self.nat(number.magnitude().clone());
            return self.ctor(Known::PreludeIntegerNonNegative, vec![n]);
        }
        let p = self.nat(number.magnitude() - BigUint::from(1u8));
        self.ctor(Known::PreludeIntegerNegative, vec![p])
    }

    /// A term of type `Natural` as a reading.
    fn term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        self.walk(cx, Job::Read(*value))
    }

    /// A term of type `Integer` as a reading (`lang.md` 3.1).
    fn int_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        self.walk(cx, Job::ReadInt(*value))
    }

    /// The one walk over terms of both types: a term of type `Integer` holds
    /// terms of type `Natural`, as `.NonNegative(n)` does, and the other way
    /// round, as `modulo(x, m)` does. The walk is a stack and not a
    /// recursion, so a term nested deeper than the checker allows gives
    /// `CoreError::TooDeep` and never runs the machine out of stack.
    fn walk(&mut self, cx: &mut Cx<'r>, first: Job<'r>) -> Result<u32, CoreError> {
        let mut jobs = vec![first];
        let mut done: Vec<u32> = Vec::new();
        let pop = |done: &mut Vec<u32>| done.pop().ok_or(CoreError::Malformed);
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                Job::Read(value) => match shape_of(cx, &self.builtins, &value)? {
                    Shape::Number(number) => {
                        let node = self.nat(number);
                        done.push(node);
                    }
                    // A chain of `.Successor` is one constant added, read in a
                    // loop: a closed length of a long list is a chain as
                    // long as the list. `natural_sum` counts down its first
                    // operand, so `natural_sum(k, t)` computes to the chain.
                    Shape::Succ(inner) => {
                        let mut count = 1u64;
                        let mut inner = inner;
                        while let Shape::Succ(next) = shape_of(cx, &self.builtins, &inner)? {
                            count = count.saturating_add(1);
                            inner = next;
                        }
                        jobs.push(Job::Succ(count));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Add(left, right) => {
                        jobs.push(Job::Call(Known::PreludeNaturalSum, 2));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Sub(left, right) => {
                        jobs.push(Job::Made(Made::Truncated, value, vec![left, right], None));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Exact(left, right, fits) => {
                        let proof = quote(cx, self.depth, &fits, QuoteMode::Folded)?;
                        jobs.push(Job::Made(Made::Difference, value, vec![left, right], Some(proof)));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Half(inner) => {
                        jobs.push(Job::Made(Made::Half, value, vec![inner], None));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Scaled(by, inner, side) => {
                        jobs.push(Job::Scaled(by, side));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Div(call, of, by) => {
                        let k = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Quotient, call, vec![of, k], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::Rem(call, of, by) => {
                        let k = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Remainder(0), call, vec![of, k], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::IntMod(call, of, by) => {
                        let m = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Modulo(0), call, vec![of, m], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    Shape::Extreme(call, left, right, larger) => {
                        let rule = if larger { Made::Maximum } else { Made::Minimum };
                        jobs.push(Job::Made(rule, call, vec![left, right], None));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Sized(call, _, _) => {
                        let node = self.atom(cx, Kind::Atom, call, Sort::Natural)?;
                        done.push(node);
                    }
                    // A call a rule of computation reads is read as what the
                    // rule gives, and read again (`lang.md` 1.5, 3.1).
                    Shape::Atom(atom) => {
                        match crate::conv::read_by_rule(cx, self.levels, self.depth, &atom)? {
                            Some(read) => jobs.push(Job::Read(read)),
                            None => {
                                let node = self.atom(cx, Kind::Atom, atom, Sort::Natural)?;
                                done.push(node);
                            }
                        }
                    }
                },
                Job::ReadInt(value) => match int_shape(cx, &self.builtins, &value)? {
                    IntShape::NonNeg(inner) => {
                        jobs.push(Job::Ctor(Known::PreludeIntegerNonNegative));
                        jobs.push(Job::Read(inner));
                    }
                    IntShape::Neg(pred) => {
                        jobs.push(Job::Ctor(Known::PreludeIntegerNegative));
                        jobs.push(Job::Read(pred));
                    }
                    IntShape::Diff(left, right) => {
                        jobs.push(Job::Call(Known::PreludeSignedDifference, 2));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    IntShape::Add(left, right) => {
                        jobs.push(Job::Call(Known::PreludeIntegerSum, 2));
                        jobs.push(Job::ReadInt(right));
                        jobs.push(Job::ReadInt(left));
                    }
                    IntShape::Negated(inner) => {
                        jobs.push(Job::Call(Known::PreludeIntegerNegation, 1));
                        jobs.push(Job::ReadInt(inner));
                    }
                    IntShape::Scaled(by, inner, side) => {
                        jobs.push(Job::IntScaled(by, side));
                        jobs.push(Job::ReadInt(inner));
                    }
                    IntShape::Floor(call, of, by) => {
                        let m = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Floored, call, vec![of, m], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Div(call, of, by) => {
                        let k = int_value(cx, &self.builtins, &by)?;
                        jobs.push(Job::Made(Made::Towards, call, vec![of, k], None));
                        jobs.push(Job::IntNumber(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Rem(call, of, by) => {
                        let k = int_value(cx, &self.builtins, &by)?;
                        jobs.push(Job::Made(Made::TowardsRemainder(0), call, vec![of, k], None));
                        jobs.push(Job::IntNumber(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Atom(atom) => {
                        let node = self.atom(cx, Kind::Int, atom, Sort::Integer)?;
                        done.push(node);
                    }
                },
                Job::Number(number) => {
                    let node = self.nat(number);
                    done.push(node);
                }
                Job::IntNumber(number) => {
                    let node = self.int(&number)?;
                    done.push(node);
                }
                Job::Succ(count) => {
                    let inner = pop(&mut done)?;
                    let k = self.nat(BigUint::from(count));
                    let node = self.call(Known::PreludeNaturalSum, vec![k, inner])?;
                    done.push(node);
                }
                Job::Call(known, arity) => {
                    let at = done.len().checked_sub(arity).ok_or(CoreError::Malformed)?;
                    let args = done.split_off(at);
                    let node = self.call(known, args)?;
                    done.push(node);
                }
                Job::Ctor(known) => {
                    let inner = pop(&mut done)?;
                    let node = self.ctor(known, vec![inner])?;
                    done.push(node);
                }
                Job::Scaled(by, side) => {
                    let inner = pop(&mut done)?;
                    let node = match side {
                        Side::Same => inner,
                        Side::Left => {
                            let k = self.nat(by);
                            self.call(Known::PreludeNaturalProduct, vec![k, inner])?
                        }
                        Side::Right => {
                            let k = self.nat(by);
                            self.call(Known::PreludeNaturalProduct, vec![inner, k])?
                        }
                    };
                    done.push(node);
                }
                Job::IntScaled(by, side) => {
                    let inner = pop(&mut done)?;
                    let node = match side {
                        Side::Same => inner,
                        Side::Left => {
                            let k = self.int(&by)?;
                            self.call(Known::PreludeIntegerProduct, vec![k, inner])?
                        }
                        Side::Right => {
                            let k = self.int(&by)?;
                            self.call(Known::PreludeIntegerProduct, vec![inner, k])?
                        }
                    };
                    done.push(node);
                }
                Job::Made(rule, call, args, proof) => {
                    let at = done.len().checked_sub(args.len()).ok_or(CoreError::Malformed)?;
                    let read = done.split_off(at);
                    let node = self.made(cx, rule, call, (args, read), proof)?;
                    done.push(node);
                }
            }
        }
        let read = pop(&mut done)?;
        if !done.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(read)
    }

    /// The node of the atom a rule makes of `call`, with `args` its
    /// arguments compared and `read` their readings. A remainder is made
    /// with its quotient, which it names (`lang.md` 3.1).
    fn made(
        &mut self,
        cx: &mut Cx<'r>,
        rule: Made,
        call: Value<'r>,
        (args, read): (Vec<Value<'r>>, Vec<u32>),
        proof: Option<TermId>,
    ) -> Result<u32, CoreError> {
        let quotient = match rule {
            Made::Remainder(_) => Some(Made::Quotient),
            Made::Modulo(_) => Some(Made::Floored),
            Made::TowardsRemainder(_) => Some(Made::Towards),
            _ => None,
        };
        let rule = match quotient {
            // The quotient of the same arguments, named as a quotient is.
            Some(of) => {
                let quotient_call = self.quotient_call(cx, of, &args)?;
                let (at, _) = self.name_made(cx, of, quotient_call, &args, read.clone(), None)?;
                match rule {
                    Made::Remainder(_) => Made::Remainder(at),
                    Made::Modulo(_) => Made::Modulo(at),
                    _ => Made::TowardsRemainder(at),
                }
            }
            None => rule,
        };
        let (at, _) = self.name_made(cx, rule, call, &args, read, proof)?;
        Ok(self.node(Node::Atom(at)))
    }

    /// The call of the quotient `rule` on `args`, as a value.
    fn quotient_call(
        &self,
        cx: &Cx<'r>,
        rule: Made,
        args: &[Value<'r>],
    ) -> Result<Value<'r>, CoreError> {
        let head = lus_kernel::read_form::made_head(&self.builtins, rule).ok_or(CoreError::Malformed)?;
        let fun = crate::make::global_value(cx, head)?;
        apply_at(cx, fun, cx.region().run(args.iter().copied()), 0)
    }

    /// The atom a rule makes, named as [`Translation::name`] names an atom:
    /// one already made of the same rule with convertible arguments is that
    /// one.
    fn name_made(
        &mut self,
        cx: &mut Cx<'r>,
        rule: Made,
        call: Value<'r>,
        args: &[Value<'r>],
        read: Vec<u32>,
        proof: Option<TermId>,
    ) -> Result<(u32, bool), CoreError> {
        let kind = Kind::of_made(rule);
        let (at, fresh) = self.name(cx, kind, args, call)?;
        if fresh {
            self.push_atom(Draft::Made {
                rule,
                args: read,
                proof,
            })?;
        }
        Ok((at, fresh))
    }

    /// The node of an atom that is a term, of sort `sort`.
    fn atom(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        value: Value<'r>,
        sort: Sort,
    ) -> Result<u32, CoreError> {
        let args = vec![value];
        let (at, fresh) = self.name(cx, kind, &args, value)?;
        if fresh {
            let term = quote(cx, self.depth, &value, QuoteMode::Folded)?;
            self.push_atom(Draft::Term { term, sort })?;
        }
        Ok(self.node(Node::Atom(at)))
    }

    /// Enters the format's side of the atom just named.
    fn push_atom(&mut self, draft: Draft) -> Result<(), CoreError> {
        let atom = match &draft {
            Draft::Term { sort, .. } => Atom::Term {
                term: TermId::new(0),
                sort: *sort,
            },
            Draft::Made { rule, .. } => Atom::Made {
                rule: *rule,
                args: Vec::new(),
                proof: None,
            },
            Draft::Product(factors) => Atom::Product(factors.clone()),
        };
        self.table.push(&atom).map_err(|()| CoreError::Malformed)?;
        self.atoms.push(draft);
        Ok(())
    }

    /// A term of type `Part` as a reading (`lang.md` 3.1).
    fn part_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        let mut jobs = vec![PartJob::Read(*value)];
        let mut done: Vec<u32> = Vec::new();
        let pop = |done: &mut Vec<u32>| done.pop().ok_or(CoreError::Malformed);
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                PartJob::Read(value) => match part_shape(cx, &self.builtins, &value)? {
                    PartShape::Literal(part) => {
                        let top = part.numerator().magnitude().clone();
                        let bottom = part.denominator().clone();
                        let node = self.node(Node::Part(top, bottom));
                        done.push(node);
                    }
                    PartShape::Sum(left, right) => {
                        jobs.push(PartJob::Call(Known::MemoryPartSum, 2));
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    PartShape::Half(inner) => {
                        jobs.push(PartJob::Call(Known::MemoryPartHalf, 1));
                        jobs.push(PartJob::Read(inner));
                    }
                    PartShape::Product(left, right) => {
                        jobs.push(PartJob::Product);
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    PartShape::Atom(atom) => {
                        let node = self.atom(cx, Kind::Part, atom, Sort::Part)?;
                        done.push(node);
                    }
                },
                PartJob::Call(known, arity) => {
                    let at = done.len().checked_sub(arity).ok_or(CoreError::Malformed)?;
                    let args = done.split_off(at);
                    let node = self.call(known, args)?;
                    done.push(node);
                }
                PartJob::Product => {
                    let right = pop(&mut done)?;
                    let left = pop(&mut done)?;
                    self.monomials(cx, left, right, Sort::Part)?;
                    let node = self.call(Known::MemoryPartProduct, vec![left, right])?;
                    done.push(node);
                }
            }
        }
        let read = pop(&mut done)?;
        if !done.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(read)
    }

    /// Adds to the table each product of unknowns that the product of the
    /// readings `left` and `right` names (`lang.md` 3.1).
    fn monomials(&mut self, cx: &mut Cx<'r>, left: u32, right: u32, sort: Sort) -> Result<(), CoreError> {
        let atoms = self.atoms.len();
        let place: Vec<Option<u32>> = (0..atoms).map(|at| Some(count(at).unwrap_or(u32::MAX))).collect();
        let mut writer = Writer::new(atoms);
        let left = writer.node(cx, &self.nodes, &place, left)?;
        let right = writer.node(cx, &self.nodes, &place, right)?;
        let builtins = self.builtins;
        let missing = {
            let reader = lus_kernel::read_form::Reader::new(cx.store(), &builtins, &self.table);
            let (Some(left), Some(right)) = (
                reader.number(left, sort, atoms),
                reader.number(right, sort, atoms),
            ) else {
                return Err(CoreError::Malformed);
            };
            self.table.missing_monomials(&left, &right)
        };
        for factors in missing {
            let value = self
                .named
                .get(self.atom_index(factors.first().copied())?)
                .map(|named| named.value)
                .ok_or(CoreError::Malformed)?;
            self.named.push(Named {
                kind: Kind::Product,
                args: Vec::new(),
                value,
                prints: [None; 2],
            });
            self.push_atom(Draft::Product(factors))?;
        }
        Ok(())
    }

    /// The atom an unknown of the table is of.
    fn atom_index(&self, unknown: Option<Unknown>) -> Result<usize, CoreError> {
        let unknown = unknown.ok_or(CoreError::Malformed)?;
        let first = self.table.first();
        first
            .partition_point(|start| *start <= unknown.0)
            .checked_sub(1)
            .ok_or(CoreError::Malformed)
    }

    /// Whether two lists of arguments are convertible place by place.
    fn all_convertible(
        &mut self,
        cx: &mut Cx<'r>,
        ours: &[Value<'r>],
        theirs: &[Value<'r>],
    ) -> Result<bool, CoreError> {
        for (one, other) in ours.iter().zip(theirs.iter()) {
            if !self.convertible(cx, one, other)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The atom for this value, and whether it is a new one. An atom whose
    /// arguments are convertible to those of one already named is that same
    /// atom (`lang.md` 3.1). A new one is entered in `named`; the caller
    /// enters its side of the format.
    fn name(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        value: Value<'r>,
    ) -> Result<(u32, bool), CoreError> {
        let prints = prints_of(cx, args);
        if let Some(at) = self.named_before(cx, kind, args, &prints)? {
            return Ok((count(at)?, false));
        }
        let at = self.named.len();
        self.named.push(Named {
            kind,
            args: args.to_vec(),
            value,
            prints,
        });
        self.know(at);
        Ok((count(at)?, true))
    }

    /// The first atom of this kind whose arguments are convertible to
    /// `arguments`. Arguments that are the very values of one named before are
    /// found by their identities; only a list the table does not hold is
    /// compared with each atom before it, and only where `prints` does not
    /// tell the two apart.
    ///
    /// # Cost
    ///
    /// One hash where the table finds the arguments. Otherwise a look at the
    /// prints of each atom of the same kind and length, and one conversion
    /// of the arguments with those of each one the prints do not tell apart.
    fn named_before(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        prints: &Prints,
    ) -> Result<Option<usize>, CoreError> {
        if let Some(key) = identities(args)
            && let Some(at) = self.by_identity.get(&(kind, key))
        {
            return Ok(Some(*at));
        }
        for at in 0..self.named.len() {
            let Some(named) = self.named.get(at) else {
                break;
            };
            if named.kind != kind || named.args.len() != args.len() || args.is_empty() {
                continue;
            }
            if prints_apart(prints, &named.prints) {
                continue;
            }
            let theirs = named.args.clone();
            Decisions::one(&cx.decisions().atoms_compared);
            if self.all_convertible(cx, args, &theirs)? {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// Whether two values are the same with nothing solved (`lang.md` 3.1
    /// reads two convertible atoms as one).
    ///
    /// A comparison that cannot be made is read as "not the same", which only
    /// splits one atom in two: the problem then says less and is harder to
    /// refute, so a goal may be lost but none is invented. Running out of
    /// depth is still reported, because that is a term the checker refuses.
    fn convertible(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<bool, CoreError> {
        converts_unsolved(cx, self.levels, self.depth, left, right)
    }

    /// The hypotheses `lang.md` 3.1 lists under "Built in", made for every
    /// atom that is an integer of a fixed-width type, and read: for each
    /// `natural(x)`, `unsigned_value_is_below_power_of_two(x)`; for each
    /// `integer(x)` of a signed `x`, `integer_range_low(x)` and
    /// `integer_range_high(x)`; and for each `integer(x)` of an unsigned `x`,
    /// `integer_natural(x)`. Each is the lemma of `fixed_integers.lus` applied
    /// to the keys and to `x`, and is numbered after the `given` hypotheses.
    /// Reading one may make atoms, the power of two of a width that is not
    /// closed among them; those are no integers of a fixed width.
    fn state_built_in(
        &mut self,
        cx: &mut Cx<'r>,
        given: usize,
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let mut made = Vec::new();
        let mut at = 0;
        while at < self.named.len() {
            let Some(named) = self.named.get(at).cloned() else {
                break;
            };
            at += 1;
            let lemmas = match named.kind {
                Kind::Atom => self.unsigned_bound(cx, &named.value)?,
                Kind::Int => self.integer_bounds(cx, &named.value)?,
                _ => Vec::new(),
            };
            for (term, ty) in lemmas {
                let number = count(given + made.len())?;
                made.push((term, ty));
                self.read_hypothesis(cx, &ty, number)?;
            }
        }
        Ok(made)
    }

    /// The bound of `value` when it is `natural(x)`, read in normal form: a
    /// definition whose body is `natural(x)` is `natural(x)` and is bounded
    /// like it.
    fn unsigned_bound(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = forced.applied() else {
            return Ok(Vec::new());
        };
        if self.builtins.global(Known::FixedIntegersNatural) != Some(id) || args.len() != 2 {
            return Ok(Vec::new());
        }
        let args = args.to_vec();
        Ok(self
            .lemma(cx, Known::FixedIntegersUnsignedValueIsBelowPowerOfTwo, &args)?
            .into_iter()
            .collect())
    }

    /// The bounds of `value` when it is `integer(x)`: the range of a signed
    /// type, or the value of an unsigned one.
    fn integer_bounds(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = forced.applied() else {
            return Ok(Vec::new());
        };
        if self.builtins.global(Known::FixedIntegersInteger) != Some(id) {
            return Ok(Vec::new());
        }
        let [sign, width, of] = args else {
            return Ok(Vec::new());
        };
        let (sign, width, of) = (*sign, *width, *of);
        let mut found = Vec::new();
        match sign_at(cx, &sign, 0)? {
            Some(Sign::Signed) => {
                for known in [
                    Known::FixedIntegersIntegerRangeLow,
                    Known::FixedIntegersIntegerRangeHigh,
                ] {
                    found.extend(self.lemma(cx, known, &[sign, width, of])?);
                }
            }
            Some(Sign::Unsigned) => {
                found.extend(self.lemma(cx, Known::FixedIntegersIntegerNatural, &[width, of])?);
            }
            None => {}
        }
        Ok(found)
    }

    /// The lemma `known` applied to `args`, and its type there. `None` where
    /// the library does not declare it.
    fn lemma(
        &mut self,
        cx: &mut Cx<'r>,
        known: Known,
        args: &[Value<'r>],
    ) -> Result<Option<(TermId, Value<'r>)>, CoreError> {
        let Some(id) = self.builtins.global(known) else {
            return Ok(None);
        };
        let declared = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let ty = eval_at(cx, &Env::empty(), declared, 0)?;
        let Value::Pi(closure, _) = force_at(cx, ty, 0)? else {
            return Ok(None);
        };
        if cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return Ok(None);
        }
        let result = close_body(cx, &closure, args, 0)?;
        let mut written = Vec::with_capacity(args.len());
        for arg in args {
            written.push(quote(cx, self.depth, arg, QuoteMode::Folded)?);
        }
        let head = crate::make::add_global(cx, id, Origin::CHECKER);
        let term = applied(cx, head, &written);
        Ok(Some((term, result)))
    }
}

/// A closed integer as a value: `.NonNegative(n)` or `.Negative(p)`.
fn int_value<'r>(cx: &Cx<'r>, builtins: &Builtins, number: &BigInt) -> Result<Value<'r>, CoreError> {
    let (ctor, n) = if *number >= BigInt::ZERO {
        (Known::PreludeIntegerNonNegative, number.magnitude().clone())
    } else {
        (Known::PreludeIntegerNegative, number.magnitude() - BigUint::from(1u8))
    };
    let ctor = builtins.ctor(ctor).ok_or(CoreError::Malformed)?;
    let n = Value::Nat(cx.region().nat(n));
    Ok(crate::make::ctor_value(cx, ctor, cx.region().run([n])))
}

// ---- reading one term -------------------------------------------------------

/// Where the literal of a product by a literal stands.
#[derive(Clone, Copy, Debug)]
enum Side {
    /// On the left: `product(k, t)`.
    Left,
    /// On the right: `product(t, k)`.
    Right,
    /// There is no product: the term is the other one unchanged, as the
    /// remainder by zero is what it divides.
    Same,
}

/// One step of the walk over a term of type `Natural` or of type `Integer`.
enum Job<'r> {
    /// Read this value of type `Natural` and leave its reading.
    Read(Value<'r>),
    /// Read this value of type `Integer` and leave its reading.
    ReadInt(Value<'r>),
    /// Leave this closed number.
    Number(BigUint),
    /// Leave this closed integer.
    IntNumber(BigInt),
    /// Take one reading and add this many ones.
    Succ(u64),
    /// Take this many readings and leave the call of this global on them.
    Call(Known, usize),
    /// Take one reading and leave this constructor of `Integer` on it.
    Ctor(Known),
    /// Take one reading and leave its product by this number.
    Scaled(BigUint, Side),
    /// The same over `Integer`.
    IntScaled(BigInt, Side),
    /// Take the readings of the arguments of this call, compared as these
    /// values, and leave the atom the rule makes of it, with the proof it
    /// takes.
    Made(Made, Value<'r>, Vec<Value<'r>>, Option<TermId>),
}

/// One step of the walk over a term of type `Part`.
enum PartJob<'r> {
    /// Read this value and leave its reading.
    Read(Value<'r>),
    /// Take this many readings and leave the call of this global on them.
    Call(Known, usize),
    /// Take two readings and leave their product.
    Product,
}

/// What a term of type `Part` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum PartShape<'r> {
    /// A literal, `1` or `m/n`.
    Literal(Rational),
    /// `part_sum(p, q)`.
    Sum(Value<'r>, Value<'r>),
    /// `part_half(p)`.
    Half(Value<'r>),
    /// `part_product(p, q)`.
    Product(Value<'r>, Value<'r>),
    /// Anything else, which is one unknown.
    Atom(Value<'r>),
}

/// Which row of the table a term of type `Part` falls in.
///
/// A literal is looked for with the term unfolded, since a name can hide
/// one, as for a term of type `Natural`, and a call of the functions of parts on
/// literals computes to one (`lang.md` 2.10). Any other call is read as it
/// was written, before its body unfolds.
fn part_shape<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<PartShape<'r>, CoreError> {
    let folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    if let Some(part) = crate::part::value(cx, &folded, 0)? {
        return Ok(PartShape::Literal(part));
    }
    if let Some((id, args)) = folded.applied() {
        if builtins.global(Known::MemoryPartSum) == Some(id)
            && let [left, right] = args
        {
            return Ok(PartShape::Sum(*left, *right));
        }
        if builtins.global(Known::MemoryPartHalf) == Some(id)
            && let [only] = args
        {
            return Ok(PartShape::Half(*only));
        }
        if builtins.global(Known::MemoryPartProduct) == Some(id)
            && let [left, right] = args
        {
            return Ok(PartShape::Product(*left, *right));
        }
    }
    // The atom is kept as it was written, so that a counterexample shows the
    // name the source gave the part.
    Ok(PartShape::Atom(folded))
}
