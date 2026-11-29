# Plumb

Plumb is a top-down verifier for physical correspondence, observational constraints, and explicit assumption lineage.

Instead of assuming a candidate theory's microscopic ontology up front, Plumb starts from established phenomena, finite-regime correspondence conditions, and versioned observational constraints — and asks what a candidate recovers, what it conflicts with, what biases or conditioning assumptions stand between them, and what remains unidentifiable or unassessed.

## Core principles

- **Phenomena first, ontology explicit.** Redshift-distance relations, galaxy rotation curves, BAO clustering peaks, and two-way radio Doppler shifts are observed phenomena. Dark matter, dark energy, and specific gravitational frameworks are declared `PhysicalOntology` assumptions — papers may build conditionally on top of them, and `plumb trace` prints the full transitive assumption ledger on every finding.
- **Stand on existing ecosystems.** Plumb orchestrates obligations, bridges, biases, and receipts; it does not reimplement Lean/Physlib, Boltzmann solvers, or statistical inference engines.
- **Honest refusals, no composite scores.** Every finding carries one algebraic disposition (`OutOfScope`, `Unassessed`, `Blocked`, or `Evaluated(ConditionalResult | Compared | Conflict | NonIdentifiable | Unresolved)`). Reports emit a Coverage Matrix with frozen denominators, never a "% verified" badge.
- **Declarative `.plumb` specifications + immutable JSON evidence.** Humans and agents author assumptions, observables, symbolic biases, bridges, and obligations in `.plumb` files; hashed data manifests, locks, and append-only receipts use strict JSON.

## Quickstart

```sh
cargo test --locked
cargo run --bin plumb -- validate
cargo run --bin plumb -- list entries
cargo run --bin plumb -- list bridges
cargo run --bin plumb -- check tests/fixtures/desi-scaling-pass.run.json
cargo run --bin plumb -- check tests/fixtures/desi-scaling-pass.run.json --out runs/example
cargo run --bin plumb -- trace runs/example/receipt.json
```

Check and format multi-domain `.plumb` examples across quantum mechanics, particle physics, gravity / quantum gravity, and cosmology:

```sh
cargo run --bin plumb -- check examples/quantum/bell_chsh.plumb
cargo run --bin plumb -- check examples/particle/anomaly_cancellation.plumb
cargo run --bin plumb -- check examples/gravity/lorentz_violation.plumb
cargo run --bin plumb -- check examples/cosmology/rotation_curve.plumb
cargo run --bin plumb -- check examples/particle/two_higgs_doublet.plumb --json
cargo run --bin plumb -- explain P0312
```

Run the pending Phase 1–4 TDD specification suite (currently red on `SPEC-RED:` by design, enforced by the live ledger gate):

```sh
cargo test --test spec -- --ignored
```

## Documentation

- [AGENTS.md](AGENTS.md) — rules for agents working in this repo (symlinked as [CLAUDE.md](CLAUDE.md))
- [CONTRIBUTING.md](CONTRIBUTING.md) — scientific review and sign-off policy
- [docs/architecture.md](docs/architecture.md) — module DAG, hashing, exit codes, and backend boundaries
- [docs/vocabulary.md](docs/vocabulary.md) — domain terms and epistemic layers

## License

[BSD 3-Clause](LICENSE).
