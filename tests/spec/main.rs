//! Pending specifications. Every test carrying a `spec: Phase N` ignore marker describes behaviour
//! plumb does not have yet and must fail on a `SPEC-RED:` assertion; `ledger` keeps that true and
//! freezes the denominators. Promote a spec by deleting its marker line in the change that makes it
//! pass, and record it under `promoted` in `ledger.json` so it can never silently regress.
#[path = "../support/mod.rs"]
mod support;

mod ledger;
mod phase1;
mod phase2;
mod phase3;
mod phase4;
