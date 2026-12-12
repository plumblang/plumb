//! Shared test harness for the `system`, `spec` and `unit` binaries. It contains no `#[test]`.
#![allow(dead_code, unused_imports)]

pub mod case;
pub mod edit;
pub mod fixtures;
#[path = "gen.rs"]
pub mod generator;
pub mod oracle;

pub use case::{Case, Checked, assert_same_verdicts, declared_expectations, declared_obligations};
pub use generator::{Gen, seeds};
pub use oracle::{Interval, Rat, rat};

#[track_caller]
pub fn bounds(finding: &plumb::domain::Finding, key: &str) -> plumb::evaluate::num::Interval {
    let (lo, hi) = finding
        .measures
        .get(key)
        .and_then(|v| v.as_interval()?.rationals())
        .unwrap_or_else(|| panic!("missing interval `{key}` in {:?}", finding.measures));
    plumb::evaluate::num::Interval::new(lo, hi)
}

pub fn for_each_parallel<T: Sync>(items: &[T], f: impl Fn(&T) + Sync) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let workers = items
        .len()
        .min(std::thread::available_parallelism().map_or(1, usize::from))
        .max(1);
    if workers <= 1 {
        for item in items {
            f(item);
        }
        return;
    }
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                let next = &next;
                let f = &f;
                scope.spawn(move || {
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(idx) else {
                            break;
                        };
                        f(item);
                    }
                })
            })
            .collect();
        for handle in handles {
            if let Err(payload) = handle.join() {
                std::panic::resume_unwind(payload);
            }
        }
    });
}
