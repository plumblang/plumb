//! Shared test harness for the `system` and `spec` binaries. It contains no `#[test]`.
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
