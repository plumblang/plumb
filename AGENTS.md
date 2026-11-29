# AGENTS.md

Rules for AI agents and human contributors working on Plumb. Read [docs/architecture.md](docs/architecture.md) and [docs/vocabulary.md](docs/vocabulary.md) for module boundaries and domain terms.

## Non-negotiable engineering & scientific rules

1. **Pure core, strict module DAG.** `src/domain/`, `src/bridges/`, `src/evaluate/`, `src/report/`, and `src/syntax/` must remain pure: no `std::fs`, no wall-clock calls, no `HashMap` iteration order (use `BTreeMap`/`BTreeSet`). All I/O belongs in `src/catalogue/`, `src/evidence/`, `src/runner/`, and `src/bin/`.
2. **One scientific claim, bias, or bridge change per PR.** Pin the exact paper/release, equation or dataset, units, axis order, conditioning assumptions, and what the check cannot establish.
3. **Pass / conflict / refusal triad.** Every checker and every new `RefusalReason` must ship with an intended pass, an intended conflict (where applicable), and an intended refusal fixture. Never weaken a tolerance, drop rows, or regenerate golden receipts just to turn CI green.
4. **Never bake model ontology into raw measurements.** Dark matter, dark energy, fiducial templates, and metric-coupling assumptions belong in `PhysicalOntology` or `ModelConditionedInference` conditioning metadata — never hidden as unconditional empirical truth.
5. **Deterministic bounds != statistical covariance.** Never add bounded systematics or numerical truncation errors in quadrature with statistical variance.
6. **Immutable revisions & strict JSON.** Never edit a published `catalogue/entries/<domain>/<id>/vN.json` revision in place; publish `v(N+1).json` with `supersedes: N` and update `catalogue/lock.json`. Reject duplicate JSON keys and unknown fields everywhere.
7. **Reuse mature ecosystems; build purpose-fit kernels cleanly.** Do not reimplement Lean 4 / Physlib or general MCMC/inference frameworks inside Plumb. Build focused, auditable Rust verification kernels (exact rationals, validated intervals, LDLT, bias forward models) and integrate with well-established external tools and published likelihood formats behind explicit, versioned backends.
8. **Code speaks for itself.** Keep comments minimal (only non-obvious invariants or physics/numeric traps) and avoid adding extra prose markdown files.

## Verification before finishing work

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo run --locked --bin plumb -- validate
```
