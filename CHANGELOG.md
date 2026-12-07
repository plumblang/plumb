# Changelog

All notable user-facing changes to Plumb are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Plumb is in `0.x` development: minor releases (`0.1`, `0.2`, …) cover user-facing feature, `std/`, documentation, or breaking language changes; patch releases (`0.1.1`, `0.1.2`, …) cover non-breaking fixes and efficiency improvements.

## [Unreleased]

### CLI & Receipts

- **Assumption burn-down (`plumb axioms`):** `plumb axioms <file> [--theory T] [--scope S] [--claim C] [--json]` sorts every assumption a module, audit or claim reaches into `discharged`, `postulates`, `calibration_floor`, `burn_down_targets` and `tested_domain`. The tested domain holds the parameter boxes a comparison's verdict is quantified over (`<compare>::box.<param>`, now of kind `parameter_domain` in receipts); they are not proof obligations, so they never count as burn-down targets. Discharged premises show their claim and checker, plus the Lean theorem and axioms. Receipts record the counts and burn-down ids in `body.axiom_summary`, `report.md` shows the five counts on one line, and each `discharged_by` records its `checker`.
- **Honest `unproved_assumption` goals:** a goal suggests `discharge_assumption` only for a declared `MathematicalPremise` or `NumericalApproximation` that a claim in the checked module may discharge. Regime approximations, standard library premises checked from your own module, referee premises under audit and generated premises keep their goal with no next step. `plumb goals` now names the assumption on each of these lines.
- **Multi-tier promotion in `broken_premise` goals:** when a dropped premise is also required by the observation that supersedes a summary, `promotion_target` and the `promote_via_supersedes` path name the deepest tier the `supersedes_for` routes reach, and the summary lists the chain. Two competing next tiers stop the chain and are named in the summary. Observations that a scope's replacement budget runs together, such as the ACT DR6 bandpowers and calibration prior beneath `planck_pr4_camspec_compressed`, now form one tier instead of being reported as an ambiguous promotion: the goal says to face them together. In goals JSON and receipts, `promotion_target` is now the list `promotion_targets`, and `promote_via_supersedes` paths carry `to_observations`.

### Core Language

- **Derivation towers across files:** a claim can discharge stated premises declared in an imported module with `discharges <premise>, ...`, and `states <proposition>` no longer needs a `discharged by` clause. A `NumericalApproximation` that states its error bound can now be discharged like a `MathematicalPremise`. `plumb axioms` and the receipt's `axiom_summary` show the cross-file proof with its claim and checker. A failed proof leaves the premise a burn-down target. The discharge must prove the same proposition and name each premise once. Standard library premises are discharged only inside the standard library, and an audit candidate discharges only its own premises (`P0342`). `examples/cosmology/derivation_tower/` audits a running-vacuum background (arXiv:1409.7048) built across three files against the lens time-delay distances.
- **Taylor-model enclosures for `consistency_graph`:** when a validated box search reaches its box limit, Plumb now encloses the remaining boxes with Taylor models (polynomials in the parameters with a rigorous remainder) and certified roots keep their parameter dependence. Comparisons that cancellation or near-singular covariance left `unresolved bound_too_loose` can now be decided without raising any search limit; a Taylor-model witness still passes the ordinary point check. Receipts record `search.escalation = taylor_model` when this decides the result.
- **`NumericalApproximation` assumption kind:** declare quadrature, surrogate and truncation error bounds apart from physical `RegimeApproximation` limits. Both behave the same in checks and audits. `regime.gl8_quadrature` in `std.cosmology.lcdm` now uses it.

### Standard Library (`std/`)

- **ACT DR6 CMB-only bandpowers (`std.cosmology.cmb.act_dr6_spectra`):** the 135 foreground-marginalized TT, TE and EE bandpowers of the ACT DR6 v1.0 release (ℓ = 576–6325) with their covariance, top-hat windows, the A_act calibration prior and the P_act efficiency range. They are the first raw-spectrum rung beneath the early-CMB compression: the `std.cosmology.cmb.act_dr6_floor` scope checks `planck_pr4_camspec_compressed` and switches to the ACT bandpowers and calibration prior (cut χ² ≤ 164.216 on 136 rows) when a candidate drops `regime.early_cmb_compression` or `ontology.standard_bbn_recombination`. Supplied bandpowers resolve exactly. Spectra from `camb.lensed_*` backend bindings (converted with `act_dr6_camb_power`) can certify a conflict, but a passing point currently stays `unresolved bound_too_loose`: the χ² enclosure widens through the 135 correlated bands.
- **ACT DR6 calibration prior lineage:** `act_dr6_calibration_prior` now also derives from `benchmark.planck_hfi_high_ell_sky`, like the SPT calibration priors, and is a one-row vector. Its zero cross-covariance with `act_dr6_cmb_only` is declared with `correlated act_dr6_calibration_factor` under `stat.act_dr6_calibration_factorized`, because the release multiplies the prior in as an independent factor. The routed ACT block evaluates as before, but a joint comparison of the prior with another Planck HFI observation, such as `planck_pr4_camspec_compressed`, is `blocked unknown_dataset_dependence`.
- **SLSN magnetar light curves (`std.astronomy.supernovae.slsn_magnetar`):** vacuum-dipole spin-down through one-zone diffusion to a rest-frame 400 nm AB peak and 30-day decline, compared with the Inserra Table 2 photometry and fitted peak–decline line. The peak phase is the point where the magnitude slope changes sign, certified to within 0.001 rest-frame days, and declared as `numeric.slsn_peak_phase`.
- **SLSN photometry always uses the certified peak phase:** the `slsn_engine.peak_400` and `slsn_engine.decline_400` rules compute the certified phase themselves instead of reading `slsn_engine.peak_phase`, so a theory that predicts a peak phase no longer replaces the certificate while `numeric.slsn_peak_phase` stays on the ledger. `slsn_engine.peak_phase` is now an output only.

## [0.2.0] - 2026-12-05

### Core Language & Verification Kernels

- **Gaussian precision matrices:** `noise gaussian(precision = P)` scores observations directly against released symmetric positive definite inverse covariance matrices (with unit scaling, row-mask marginalization, `"includes"` nuisance pooling, and linear-fit factor emission).
- **Quantified certified quadrature:** `certified_quadrature` claims now verify integral bounds over finite `forall` parameter boxes (including parameter-dependent integration limits), with certified conflict detection and `unresolved bound_too_loose` when the work budget is exhausted.
- **Bounded systematic budget projection & verdict parity:** `consistency_graph` now projects singleton and dual lower bounds along bounded systematic directions, and validated passes that rely on a nonzero bounded shift now report `systematics_limited` with `chi2_no_sys.lo` and `chi2_with_sys.hi`, matching the exact affine solver.
- **Substantial verification & Lean speed-ups:** faster dyadic rational arithmetic, outward-rounded intervals, component-aware Bareiss LDLT factorization, parallelized Lean 4 claim verification with cached native kernel compilation, prediction/certificate reuse in consistency search, and work-stealing `plumb validate`.

### CLI, Caching & Editors

- **Authenticated audit & scope-pack cache:** added MAC-verified persistent caching keyed by a full cryptographic build ID, along with `plumb cache status` and `plumb cache clean [--all]`.
- **Editor syntax updates:** updated VS Code TextMate and `tree-sitter-plumb` grammars for `precision` Gaussian noise and quantified `certified_quadrature` syntax.

## [0.1.0] - 2026-12-04

### Migrating from 0.0.1

- The current source requires `plumb.axis_manifest/v1`, `plumb.table/v1`, and `plumb.matrix/v1` for raw JSON artifacts. The released `0.0.1` binary uses the corresponding `/v0` tags. Regenerate projections with the current extractors, or update the schema tags and recompute each table or matrix's `axis_manifest_sha256` from the updated axis file. Run `plumb lock` in the workspace to refresh its pins.
- Current receipts put fitted factors under `body.emitted`, replacing the released `0.0.1` field `body.emitted_artifacts`. Rerun the original checks or audits with a fresh `--out` directory to generate current receipts, and update consumers to read the new field.

### Core Language & Verification Kernels

- **Theory composition & variants:** `assumptions` bundles, `mixin` / `include`, `extends ... without ...`, and scoped `variant V of T { free / swap def / swap predict / relax }` with grant provenance and minimal `assumption_hitting_sets` from MUS conflict cores.
- **Explicit domain guards & coupled domains:** `def f(x) when <pred> = <body>` certified `DomainViolation` / `Unresolved(BoundTooLoose)` guards, coupled theory `where` constraints intersected with parameter boxes, and structured multi-key `Axes` rows (`x=..., y=...`).
- **Tables, vectors, matrices & interpolation:** `lookup(r in t where <pred>, <expr>)`, `len(t)`, zero-based `t[i]["col"]`, `sum`/`prod` over integer `range(lo, hi)`, vector/matrix literals (`dot`, `matvec`, `transpose`), indexed `Matrix[unit]` artifacts, and certified `interp_linear` / `interp_monotone` enclosures.
- **Complete affine factors & projected reductions:** `fit ... projected by B [discard contrasts] [rounding <= r] emit` with standalone `valid on ...` and `defect <= ...` gates enforced in `pin` stacking, backed by rounding-aware certified covariance projection (`ProjectedSpdCertificate`).
- **Scope completeness & fidelity promotion:** dof-calibrated `accept chi2 <= alpha`, non-blocking scope `note` entries, executable `accept q_dmap <= T`, cross-scope `share witness with`, `by exclusion_contour` published endpoint checks in frozen scopes, `supersedes_for` tier promotion preserving fidelity budgets, and `coverage.joint_excluded` separation.
- **Verification kernel ceilings:** adaptive interval precision escalation (80→384 bits) and depth-24 quadrature bisection, configurable self-diagnosing `SearchBudget` caps, existential shared signed bounded offsets in dense covariance comparison, proved MUS `conflict_core.minimal` / `conflict_cores.complete` certification, exact-rational multivariate SOS polynomial positivity, and circular/exponential symbolic identities.
- **Selective imports & manifest precision:** lexically scoped selective import dependency closure and case-sensitive manifest role resolution with Damerau–Levenshtein authoring hints.
- **Lean 4 & Boltzmann backends:** zero-ceremony Lean 4 integration (any installed toolchain, transitive dependency-closure replay, read-only `.lake` reuse, `Rat` / polymorphic `OrderedField` / Mathlib `Real` lowering, contextual `by lean refute`, and flagship Etherington distance-duality proof), plus native CAMB (`--camb`) and updated CLASS (`reio_none`) adapters with optional pins and silent provenance.

### Standard Library (`std/`) & Data Formats

- **Broadened cosmology & astronomy (`std/`):** 265 verified `std/` modules across 31+ namespaces and 239 `examples/` modules, including SPT-3G D1 EE, joint ACT+Planck+SPT lensing, FIRAS spectral distortions, SZ/molecular CMB thermometry, SDSS/BOSS/eBOSS/DESI BAO & RSD & peculiar velocities, KiDS-1000/HSC Y3/DES 3×2pt weak lensing, eRASS1/Planck/SPT/Mantz clusters, GW170817 joint strain+VLBI + LVK dark sirens + megamasers + TDCOSMO, Tripp/host-environment/drift/rate SN Ia modules, subgiant/47 Tuc WD/high-$z$ stellar ages, cosmic SFH/ZFOURGE/UniverseMachine/JWST galaxy formation, Planck $\tau$/Gunn–Peterson/HERA Phase II/EDGES–SARAS 3/Ly$\alpha$ thermal history/primordial $^7\text{Li}$, and two-release BBN nuclear-rate prescriptions.
- **Broadened cross-field physics (`std/`):** interacting-neutrino BBN+CMB+muon $g-2$ scopes, screened fifth forces, 3-pulsar dipole/$\dot{G}$ covariance, GWTC-4/GW250114/EHT shadows, Oklo/clocks/ESPRESSO $\alpha$-variation, NuFIT/JUNO/DESI/KATRIN joint neutrino mass, NA64$\mu$, thermal/warm/dwarf-rotation/LZ dark-matter & ALP checks, and electronic+muonic hydrogenic Yukawa shifts.
- **Extended data ingest & `"includes"` pooling:** pure-Rust FITS `BINTABLE` and lossless tiled images (`NOCOMPRESS`, `GZIP_1/2`, `RICE_1`), RFC-4180 quoted CSV, Draft 2020-12 JSON Schemas (`schemas/v1/{axis_manifest,table,matrix}.schema.json`), optional `axis_manifest_sha256` / plain JSON numbers, and validated `"includes"` covariance-folding deduplication.

### CLI, Editors, Receipts & Release Packaging

- **Zero-ceremony CLI & onboarding:** lock-free `plumb check` / `std.*` `plumb audit` with silent input/provenance hashing (`--locked` opt-in for CI/archival), `plumb init [--template basic|data|audit|lean]`, `--fix` strict at-claim mode, structured `--json` static refusals, `plumb list {units,roles,modules,scopes,checkers}`, `plumb show <scope>`, `--deny`, and overhauled `guide/` + `llms.txt`.
- **Editor ecosystem:** built-in stdio LSP 3.17 (`plumb lsp`), updated VS Code extension (`editors/vscode/`), `tree-sitter-plumb` grammar + Helix/Neovim/Zed configs covering all current syntax with automated `KNOWN_UNITS` parity tests.
- **Hardened release & distribution:** fat-LTO stripped release builds, mandatory SHA-256 verification in shell/PowerShell/npm installers, GitHub Immutable Releases with SLSA attestations, automated CI (`ci.yml` with `PLUMB_REQUIRE_LEAN=1`), and automated release publishing to Homebrew, Scoop, crates.io, npm OIDC, WinGet, VS Code Marketplace, and Open VSX.
