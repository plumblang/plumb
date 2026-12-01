# Changelog

All notable user-facing changes to Plumb are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Plumb is currently **pre-`0.1.0` (unfrozen)** — no versioned release has been published yet; the first public release will be **`0.1.0`**.

## [Unreleased]

### Core Language & Verification Kernels
- Unified `.plumb` compiler, multi-module resolver, dimensional/role/epistemic typechecker, and pure deterministic verification core.
- Exact rational arithmetic, outward-rounded intervals, certified adaptive Gauss-Legendre quadrature, exact IAU 2015 transcendental parsec power tracking, exact $LDL^T$ SPD covariance checks, and Lean 4 certificate verification.
- Unified dependency graph with stack-safe cycle detection (`P0330`), circular calibration refusal (`CircularCalibration`), aliased/shared-posterior data-leaf refusal (`UnknownDatasetDependence`), and cross-observable `includes` covariance aliasing refusal.
- Affine observable stacking with coherent shared Gaussian nuisance & bounded systematic pooling and exact differential bias cancellation.
- Certified `consistency_graph` joint feasibility checker over compact parameter boxes with deterministic Minimal Conflict Cores (`conflict_core`).

### Standard Library (`std/`) & Lockfiles
- Clean `artifact ... from "..."` syntax backed by exact-byte SHA-256 lockfiles (`std/lock.json` and workspace `plumb.lock`) via `plumb lock` / `plumb lock --check`.
- 20 verified `std/` modules including the 6-module astronomical and cosmological distance ladder (`std.astronomy.{parallax,cepheids,sne_ia}`, `std.cosmology.{recombination,cmb_bao,hubble_ladder}`) with official DESI DR2 13-row `ALL_GCcomb` data.
- `std.quantum`, `std.atomic`, `std.thermo` and `std.materials`: the Storz 2023 loophole-free Bell record, the fine-structure-constant triad with its certified Cs-Rb conflict, the frozen `std.atomic.alpha_variation_audit` scope, exact SI 2019 radiation and electrical constants, the Fixsen 2009 CMB temperature, superconducting gap ratios and the diamond heat capacity.

### CLI, Receipts & Built-In User Guide
- Unified `plumb.receipt/v1` + deterministic `plumb.audit_body/v1` atomic receipts (`plumb check --out`), `plumb trace`, `plumb compare`, `plumb fmt`, `plumb validate`, `plumb explain`, `plumb list checkers`, `plumb show`, and `plumb export-lean`.
- Website-ready user guide (`guide/`), AI-agent index (`llms.txt`), and offline built-in `plumb doc` CLI (`plumb doc <topic>`, `plumb doc std.<module>`, `--search`, `--all`, `--llms`, `--json`) with CI-tested runnable examples.
