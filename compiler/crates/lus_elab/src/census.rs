//! Counts of the goals the checker decides, by the place that asks them,
//! written to the standard error at the end of a run when the variable
//! `LUS_ASKS` is set. They measure; nothing reads them back.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// What one place asked.
#[derive(Default, Clone, Copy)]
pub struct Stat {
    /// Questions asked there.
    pub calls: u64,
    /// Answers found in the table of answers kept.
    pub kept: u64,
    /// Goals proved.
    pub proved: u64,
    /// Goals refuted.
    pub refuted: u64,
    /// Goals that wait on an unknown.
    pub waits: u64,
    /// Errors of the compiler.
    pub failed: u64,
    /// Decisions run (`Decide::ask` and `Decide::solve`) under the place.
    pub decisions: u64,
    /// Time of those decisions.
    pub time: Duration,
}

thread_local! {
    static ON: bool = std::env::var_os("LUS_ASKS").is_some();
    static TABLE: RefCell<BTreeMap<String, Stat>> = const { RefCell::new(BTreeMap::new()) };
    static OUTER: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    static INSIDE: Cell<u32> = const { Cell::new(0) };
    static BATCHES: RefCell<Vec<(Duration, u64)>> = const { RefCell::new(Vec::new()) };
}

/// Runs the decisions at the end of one definition and keeps their time and
/// count.
pub fn batch<T>(body: impl FnOnce() -> T) -> T {
    if !on() {
        return body();
    }
    let before = TABLE.with(|table| table.borrow().get("end").map_or(0, |stat| stat.decisions));
    let start = Instant::now();
    let made = body();
    let spent = start.elapsed();
    let after = TABLE.with(|table| table.borrow().get("end").map_or(0, |stat| stat.decisions));
    BATCHES.with(|batches| {
        batches
            .borrow_mut()
            .push((spent, after.saturating_sub(before)))
    });
    made
}

/// Whether counts are kept.
pub fn on() -> bool {
    ON.with(|on| *on)
}

/// Adds to the counts of a place.
pub fn note(place: &str, add: impl FnOnce(&mut Stat)) {
    if !on() {
        return;
    }
    TABLE.with(|table| add(table.borrow_mut().entry(place.to_string()).or_default()));
}

/// Runs `body` as the place `place`; a place inside another counts its
/// decisions to the outer one.
pub fn within<T>(place: impl FnOnce() -> String, body: impl FnOnce() -> T) -> T {
    if !on() {
        return body();
    }
    OUTER.with(|outer| outer.borrow_mut().push(place()));
    let made = body();
    OUTER.with(|outer| outer.borrow_mut().pop());
    made
}

/// Runs one decision and counts its time to the outermost place.
pub fn decision<T>(body: impl FnOnce() -> T) -> T {
    if !on() {
        return body();
    }
    let depth = INSIDE.with(|inside| {
        let was = inside.get();
        inside.set(was.saturating_add(1));
        was
    });
    let start = Instant::now();
    let made = body();
    let spent = start.elapsed();
    INSIDE.with(|inside| inside.set(depth));
    if depth == 0 {
        let place = OUTER.with(|outer| {
            outer
                .borrow()
                .first()
                .cloned()
                .unwrap_or_else(|| "other".to_string())
        });
        note(&place, |stat| {
            stat.decisions = stat.decisions.saturating_add(1);
            stat.time = stat.time.saturating_add(spent);
        });
    }
    made
}

/// Writes the counts to the standard error.
pub fn report() {
    if !on() {
        return;
    }
    TABLE.with(|table| {
        let table = table.borrow();
        let total: Duration = table.values().map(|stat| stat.time).sum();
        eprintln!(
            "asks: {:>40} {:>7} {:>6} {:>7} {:>6} {:>6} {:>4} {:>7} {:>9} {:>5}",
            "place", "calls", "kept", "proved", "refut", "waits", "err", "decide", "ms", "%"
        );
        let mut rows: Vec<_> = table.iter().collect();
        rows.sort_by_key(|row| std::cmp::Reverse(row.1.time));
        for (place, stat) in rows {
            let share = match total.as_nanos() {
                0 => 0.0,
                all => stat.time.as_nanos() as f64 * 100.0 / all as f64,
            };
            eprintln!(
                "asks: {:>40} {:>7} {:>6} {:>7} {:>6} {:>6} {:>4} {:>7} {:>9.1} {:>5.1}",
                place,
                stat.calls,
                stat.kept,
                stat.proved,
                stat.refuted,
                stat.waits,
                stat.failed,
                stat.decisions,
                stat.time.as_secs_f64() * 1000.0,
                share
            );
        }
        eprintln!(
            "asks: total decision time {:.1} ms",
            total.as_secs_f64() * 1000.0
        );
        BATCHES.with(|batches| {
            let mut all = batches.borrow().clone();
            all.sort_by_key(|one| std::cmp::Reverse(one.0));
            let total: Duration = all.iter().map(|one| one.0).sum();
            let ms = |d: Duration| d.as_secs_f64() * 1000.0;
            eprintln!("asks: end batches {} total {:.1} ms", all.len(), ms(total));
            for limit in [1.0, 5.0, 20.0, 50.0] {
                let above: Vec<_> = all.iter().filter(|one| ms(one.0) >= limit).collect();
                let sum: Duration = above.iter().map(|one| one.0).sum();
                let holes: u64 = above.iter().map(|one| one.1).sum();
                eprintln!(
                    "asks: batches >= {limit} ms: {} holding {:.1} ms, {holes} holes",
                    above.len(),
                    ms(sum)
                );
            }
            let top: Vec<String> = all
                .iter()
                .take(12)
                .map(|one| format!("{:.0}ms/{}", ms(one.0), one.1))
                .collect();
            eprintln!("asks: largest {}", top.join(" "));
        });
        let (same, heads) = lus_core::conv::decided_compared();
        eprintln!("asks: conversion compared decided holes by goal {same}, by head {heads}");
    });
}
