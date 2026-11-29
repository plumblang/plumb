//! Pending specifications. Every `#[ignore = "spec: ..."]` test describes behaviour plumb does not
//! have yet and must fail on a `SPEC-RED:` assertion; `ledger` keeps that true and freezes the
//! denominators. Promote a spec by deleting its `#[ignore]` line in the change that makes it pass.
#[path = "../support/mod.rs"]
mod support;

mod ledger;
mod phase1;
mod phase2;
mod phase3;
mod phase4;
