# Plumb

Plumb is a Lean/Mathlib-inspired formal verification language for empirical and theoretical physics — tracking physical correspondence, observational constraints, compositional bias pipelines, circular dependencies, indirect contradictions, and explicit assumption lineage.

Instead of assuming a candidate theory's microscopic ontology up front or hardcoding isolated benchmark numbers, Plumb builds **`.plumb` all the way up** from a tiny pure Rust kernel and an independently verified `.plumb` standard library (`std/`): from fundamental metrology, units, constants, and early astronomy up through the full astronomical/cosmological distance ladder, particle/QFT, gravity, and quantum mechanics.

## Core principles

- **`.plumb` all the way up, raw files for data only.** Units, constants, assumptions, shared systematics, established measurements, theories, bridges, verified results, and audit scopes are authored in `.plumb`. External files are strictly content-addressed bulk data artifacts (tables, covariance matrices, axis manifests, Lean `.olean` certificates), lockfiles, and emitted `receipt.json`.
- **Phenomena first, ontology explicit.** Parallax angles, redshift-distance relations, galaxy rotation curves, BAO peaks, and two-way Doppler shifts are observed phenomena. Dark matter, dark energy, fiducial templates, and metric couplings are declared `PhysicalOntology` assumptions — models may build conditionally on top of them, and `plumb trace` prints the full transitive assumption ledger on every finding.
- **Stacking, bias cancellation, and global consistency.** Results stack across versioned `.plumb` imports. Shared Gaussian nuisances and bounded systematics compose and cancel by canonical identity, deterministic bounds never mix into statistical covariance, circular derivations/calibrations are caught, and indirect contradictions across linked measurements are exposed cleanly.
- **Honest refusals, no composite scores.** Every finding carries one algebraic disposition (`OutOfScope`, `Unassessed`, `Blocked`, or `Evaluated(ConditionalResult | Compared | Conflict | NonIdentifiable | Unresolved)`). Reports emit a Coverage Matrix with frozen denominators, never a "% verified" badge.
- **Stand on existing ecosystems.** Plumb owns the `.plumb` language, dependency/consistency graph, bias algebra, deterministic verification kernels (exact rationals, validated intervals, certified quadrature, LDLᵀ), and receipts; external formal proofs (`Lean 4` / `Physlib`) attach as explicit versioned backends.

## Quickstart

```sh
cargo test --locked
cargo run --locked --bin plumb -- validate
```

Lock workspace `.plumb` modules and `from "..."` data artifacts, check modules across domains, and inspect receipts:

```sh
cargo run --locked --bin plumb -- lock examples
cargo run --locked --bin plumb -- lock --check examples
cargo run --locked --bin plumb -- check examples/quantum/bell_chsh.plumb
cargo run --locked --bin plumb -- check examples/particle/anomaly_cancellation.plumb
cargo run --locked --bin plumb -- check examples/gravity/lorentz_violation.plumb
cargo run --locked --bin plumb -- check examples/cosmology/rotation_curve.plumb
cargo run --locked --bin plumb -- check examples/cosmology/desi_bao.plumb
cargo run --locked --bin plumb -- check examples/particle/two_higgs_doublet.plumb --json
cargo run --locked --bin plumb -- export-lean examples/particle/anomaly_cancellation.plumb
cargo run --locked --bin plumb -- explain P0312
```

## Documentation

- [docs/architecture.md](docs/architecture.md) — guiding vision, `.plumb`-all-the-way-up stack, pure Rust DAG, graph checks, and backend boundaries
- [docs/vocabulary.md](docs/vocabulary.md) — domain terms, epistemic layers, and bias/graph vocabulary
- [AGENTS.md](AGENTS.md) — engineering & scientific rules for agents and contributors (symlinked as [CLAUDE.md](CLAUDE.md))
- [CONTRIBUTING.md](CONTRIBUTING.md) — scientific review and sign-off policy

## License

[BSD 3-Clause](LICENSE).
