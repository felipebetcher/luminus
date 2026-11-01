//! Measurement only: timers and counters of the decision of holes, printed
//! at exit when `LUS_HOLEPROF` is set.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

thread_local! {
    static ON: Cell<Option<bool>> = const { Cell::new(None) };
    static P: RefCell<Prof> = RefCell::new(Prof::default());
    static CTX: Cell<&'static str> = const { Cell::new("") };
    static NAMES: RefCell<BTreeMap<(&'static str, &'static str), &'static str>> = RefCell::new(BTreeMap::new());
}

pub struct Ctx(&'static str);

pub fn context(name: &'static str) -> Ctx {
    Ctx(CTX.with(|c| c.replace(name)))
}

impl Drop for Ctx {
    fn drop(&mut self) {
        CTX.with(|c| c.set(self.0));
    }
}

fn named(name: &'static str) -> &'static str {
    let ctx = CTX.with(Cell::get);
    if ctx.is_empty() {
        return name;
    }
    NAMES.with(|n| {
        *n.borrow_mut()
            .entry((ctx, name))
            .or_insert_with(|| Box::leak(format!("{ctx}/{name}").into_boxed_str()))
    })
}

#[derive(Default)]
struct Prof {
    timers: BTreeMap<&'static str, (u64, u128)>,
    counts: BTreeMap<&'static str, u64>,
    seen: BTreeMap<&'static str, BTreeSet<Vec<u64>>>,
    last: BTreeMap<&'static str, Vec<Vec<u64>>>,
    depth: u32,
}

pub fn on() -> bool {
    ON.with(|on| match on.get() {
        Some(value) => value,
        None => {
            let value = std::env::var_os("LUS_HOLEPROF").is_some();
            on.set(Some(value));
            value
        }
    })
}

pub struct Timer {
    name: &'static str,
    start: Option<Instant>,
}

pub fn timer(name: &'static str) -> Timer {
    Timer {
        name: if on() { named(name) } else { name },
        start: on().then(Instant::now),
    }
}

impl Drop for Timer {
    fn drop(&mut self) {
        if let Some(start) = self.start {
            let took = start.elapsed().as_nanos();
            P.with(|p| {
                let mut p = p.borrow_mut();
                let entry = p.timers.entry(self.name).or_default();
                entry.0 += 1;
                entry.1 += took;
            });
        }
    }
}

/// A timer of the outermost call only.
pub struct Outer(Option<Timer>);

pub fn outer(name: &'static str) -> Outer {
    if !on() {
        return Outer(None);
    }
    let first = P.with(|p| {
        let mut p = p.borrow_mut();
        p.depth += 1;
        p.depth == 1
    });
    Outer(first.then(|| timer(name)))
}

impl Drop for Outer {
    fn drop(&mut self) {
        if on() {
            self.0.take();
            P.with(|p| p.borrow_mut().depth -= 1);
        }
    }
}

pub fn add_time(name: &'static str, ns: u128) {
    if on() {
        P.with(|p| {
            let mut p = p.borrow_mut();
            let entry = p.timers.entry(name).or_default();
            entry.0 += 1;
            entry.1 += ns;
        });
    }
}

pub fn count(name: &'static str, by: u64) {
    if on() {
        let name = named(name);
        P.with(|p| *p.borrow_mut().counts.entry(name).or_default() += by);
    }
}

/// Whether `key` was seen under `set` since the set was last cleared, and
/// marks it seen.
pub fn seen(set: &'static str, key: Vec<u64>) -> bool {
    if !on() {
        return false;
    }
    P.with(|p| !p.borrow_mut().seen.entry(set).or_default().insert(key))
}

/// Compares a list of keys with the last list given under `set`: counts the
/// length, the shared prefix, and whether the last is a prefix of this one.
pub fn list(set: &'static str, keys: Vec<Vec<u64>>) {
    if !on() {
        return;
    }
    P.with(|p| {
        let mut p = p.borrow_mut();
        let last = p.last.remove(set).unwrap_or_default();
        let shared = last.iter().zip(&keys).take_while(|(a, b)| a == b).count();
        let extends = shared == last.len() && !last.is_empty();
        let total = keys.len() as u64;
        let name =
            |what: &str| -> &'static str { Box::leak(format!("{set}.{what}").into_boxed_str()) };
        *p.counts.entry(name("lists")).or_default() += 1;
        *p.counts.entry(name("items")).or_default() += total;
        *p.counts.entry(name("shared_prefix")).or_default() += shared as u64;
        *p.counts.entry(name("extends_last")).or_default() += u64::from(extends);
        p.last.insert(set, keys);
    });
}

pub fn clear_seen() {
    if on() {
        P.with(|p| {
            let mut p = p.borrow_mut();
            p.seen.clear();
            p.last.clear();
        });
    }
}

pub fn report() {
    if !on() {
        return;
    }
    P.with(|p| {
        let p = p.borrow();
        eprintln!("== hole profile: timers (calls, ms)");
        for (name, (calls, ns)) in &p.timers {
            eprintln!("{name:40} {calls:10} {:10.1}", *ns as f64 / 1e6);
        }
        eprintln!("== counts");
        for (name, value) in &p.counts {
            eprintln!("{name:40} {value:12}");
        }
    });
}
