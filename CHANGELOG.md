# Changelog

All notable user-facing changes to Plumb are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Plumb is currently **pre-`0.1.0` (unfrozen)** — manual `0.0.x` releases are cut for installation and testing while syntax, schemas, and `std/` remain unfrozen until `0.1.0`.

## [Unreleased]

### Migrating from 0.0.1

- The current source requires `plumb.axis_manifest/v1`, `plumb.table/v1`, and `plumb.matrix/v1` for raw JSON artifacts. The released `0.0.1` binary uses the corresponding `/v0` tags. Regenerate projections with the current extractors, or update the schema tags and recompute each table or matrix's `axis_manifest_sha256` from the updated axis file. Run `plumb lock` in the workspace to refresh its pins.
- Current receipts put fitted factors under `body.emitted`, replacing the released `0.0.1` field `body.emitted_artifacts`. Rerun the original checks or audits with a fresh `--out` directory to generate current receipts, and update consumers to read the new field.

### Core Language & Verification Kernels

- Direct exact-rational and interval claims can sum or multiply pinned table rows with units on every column. Reusable rules can limit the domain of their inputs.
- Comparisons can test a published two-sided scalar interval under its named statistical construction. A measured centre with unspecified uncertainty now produces a refusal when used as a statistical input on either side.
- Theories declare role predictions with `predict` and attach premises with `assuming`. A `rule` maps roles to roles, and a scope names each obligation with `check`.
- Symbolic derivatives, piecewise expressions, and trigonometric and hyperbolic functions extend the supported identity and bound checks.
- Unified `.plumb` compiler, multi-module resolver, dimensional/role/epistemic typechecker, and pure deterministic verification core.
- Exact rational arithmetic, outward-rounded intervals, certified adaptive Gauss-Legendre quadrature, exact IAU 2015 transcendental parsec power tracking, exact $LDL^T$ SPD covariance checks.
- Lean 4 verifies sidecar proofs and named theorems from pinned local Lake projects against Plumb-generated propositions and checks their transitive axioms.
- Unified dependency graph with stack-safe cycle detection (`P0330`), circular calibration refusal (`CircularCalibration`), aliased/shared-posterior data-leaf refusal (`UnknownDatasetDependence`), and cross-observable `includes` covariance aliasing refusal.
- Affine observable stacking with coherent shared Gaussian nuisance & bounded systematic pooling and exact differential bias cancellation.
- Certified `consistency_graph` joint feasibility checker over compact parameter boxes with bounded MARCO all-MUS enumeration (`conflict_cores`, `conflict_cores.complete`), two-sided `chi2_min.lo`/`chi2_min.hi` enclosures, declared-unit parameter/witness reporting, independent-partition tension (`q_dmap.lo`/`q_dmap.hi`), and conflict-only fixed-binding ledger polarity (`<name>::fixed.<p>`).
- Frozen referee scope policies (`baseline`, `limit price <= N, free_parameters <= M`, `alpha <p>`, `allow <assumptions>`), automatic admission of referee-discharged `MathematicalPremise`s under audit, candidate complexity ledger (`free_parameters`, constant-folded `numeric_literals`, `dropped_assumptions`, `price`), semantic unused-parameter detection, and machine-readable `audit_summary` (`status`, `next_action`).

### Standard Library (`std/`) & Lockfiles

- New measurements and worked examples cover condensed-matter transport and spectroscopy, civil reactor neutrinos, weak decay, collider measurements, precision metrology, and astronomical distance and radiation measurements. The reference lists the modules by field and includes runnable comparisons. [Standard library reference](guide/08-std-reference.md)
- Clean `artifact ... from "..."` syntax backed by exact-byte SHA-256 lockfiles (`std/lock.json` and workspace `plumb.lock`) via `plumb lock` / `plumb lock --check`.
- Verified `std/` library including the 6-module astronomical and cosmological distance ladder (`std.astronomy.{parallax,cepheids,sne_ia}`, `std.cosmology.{recombination,cmb_bao,hubble_ladder}`) with official DESI DR2 13-row `ALL_GCcomb` data, plus quantum, atomic, thermodynamic, materials, nuclear, orbital, and structure-growth modules.

### CLI, Receipts, Schemas & Packaging
- Unified `plumb.receipt/v1` + deterministic `plumb.audit_body/v1` atomic receipts (`plumb check --out`), hash-chained `--parent <receipt.json>` attempt links (`predecessor_attempt_id`) verifying receipt digests, execution state, scope, and `std` lock, `plumb trace`, `plumb compare`, `plumb fmt`, `plumb validate`, `plumb explain`, `plumb list checkers`, `plumb show`, `plumb lean goal`, `plumb lean init`, and `plumb doctor --lean`.
- `plumb audit` checks a candidate against a frozen scope with an optional shared witness. `plumb parity` exports per-block chi-squared and Gaussian log-likelihood values at fixed parameter points.
- Machine-checked JSON Schemas (`schemas/v1/{receipt,lock,parity}.schema.json`), cross-platform CI (`plumb fmt --check`, real Lean 4 checks, macOS/Windows smoke), and multi-target release packaging config (`dist-workspace.toml`).
- Website-ready user guide (`guide/`), AI-agent index (`llms.txt`), and offline built-in `plumb doc` CLI (`plumb doc <topic>`, `plumb doc std.<module>`, `--search`, `--all`, `--llms`, `--json`) with CI-tested runnable examples.
