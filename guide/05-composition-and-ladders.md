# 5. Stacking Modules, Lineage & Indirect Contradictions

Plumb is built so scientific knowledge stacks cleanly across modules — just like theorems stack in a proof assistant.

## Compositional Stacking Across Modules

A module can import verified upstream modules, reuse their constants, formulas, assumptions, shared systematics, and observables, and stack new derived observables or comparisons on top:

- **Affine observable stacking:** Write `value obs_b - obs_a` or `value 2 * obs_a + obs_b`. Plumb automatically propagates noise covariances, pools or cancels shared nuisances and bounded systematics, and inherits every upstream assumption and `valid when` premise.
- **Explicit lineage (`derived from`):** When a published summary (like SH0ES `shoes_2022_h0`) was inferred from earlier rungs (`shoes_2022_mb0`, `shoes_hubble_flow_aB`, `ngc4258_maser`, `lmc_deb`), declare `derived from ...`. Plumb transitively collects every upstream assumption into the finding's `AssumptionLedger` and blocks downstream checks if an upstream obligation failed or was blocked.
- **Conditioning (`conditioned on ... requires ... [valid when ...]`):** A model compared against a conditioned `inference` must grant every required assumption — on the `theory` itself or on a `bridge` or `reduction` the comparison actually evaluates (or Plumb refuses with `IncompatibleConditioning`). A grant on a bridge the comparison does not use counts for nothing and never reaches its ledger. If `valid when` is present, Plumb certifies the predicate row by row (against the full parameter box in `consistency_graph`) and refuses with `DomainViolation` if it fails or cannot be certified.

## Roles Connect Models to Data

A bridge targets a **role**, not a dataset, so stacking a new record onto an existing model needs no new bridge: declare the record with the role it measures and compare. Two mechanisms extend this across modules.

### Reductions: Reaching a Role the Theory Does Not Bridge

A `reduction` is a reviewed map from roles to roles. When a comparison needs a role that no bridge of the theory targets, Plumb composes reductions from the roles the theory does produce (at most six deep), puts every reduction's `grants` on the ledger, and records the chain in `bridge_id`. Here the theory only knows an expansion rate and an extra-radiation parameter; two reductions carry them to the measured product $H_0 r_d$:

<!-- plumb:check -->
```plumb
assumption stat.g: StatisticalModel
assumption ontology.recomb: PhysicalOntology "Standard recombination history."
assumption regime.background: RegimeApproximation "Flat background expansion."

role particle.delta_neff: Dimensionless
role early.drag_horizon: Mpc
role early.rate: km/s/Mpc
role early.rate_times_drag: km/s

inference product_fit: Scalar[early.rate_times_drag]
  value 10187.1 km/s
  noise gaussian(sigma := 10 km/s) assuming stat.g
  conditioned on background_fit requires ontology.recomb, regime.background

theory early_universe
  param H0: km/s/Mpc
  param dneff: Dimensionless in [0, 2]

bridge rate: early_universe -> early.rate
  => H0

bridge neff: early_universe -> particle.delta_neff
  => dneff

reduction drag_from_neff: (particle.delta_neff) -> early.drag_horizon
  grants ontology.recomb
  => 147 Mpc * (1 - delta_neff / 100)

reduction product_from_background: (early.rate, early.drag_horizon) -> early.rate_times_drag
  grants regime.background
  => rate * drag_horizon

-- No bridge targets `early.rate_times_drag`: the chain is composed, and `dneff` takes its declared box.
compare product_through_reductions: product_fit ~ early_universe
  at H0 := 70 km/s/Mpc
  accept chi2 <= 4
  expect compared
  := by consistency_graph

-- Three or more extra species shorten the ruler too far for any point of the box.
compare product_excludes_large_neff: product_fit ~ early_universe
  at H0 := 70 km/s/Mpc, dneff in [3, 5]
  accept chi2 <= 4
  expect conflict certified_enclosure
  := by consistency_graph
```

A bridge of the theory always outranks a reduction; two reductions that both reach the role are refused as `ambiguous_bridge`, and a cycle of reductions is `P0330`.

### Inheritance: Variants That Face Their Consequences

`theory Child extends Parent` inherits parameters, defs, grants, and bridges. An inherited bridge is evaluated in the child, so it reads whatever the child replaced — and, once the child replaces something the bridge reads, the bridge **stops granting** what it granted for the parent. A variant therefore cannot change the physics and keep the parent's premises for free:

<!-- plumb:check -->
```plumb
assumption stat.g: StatisticalModel
assumption regime.standard: RegimeApproximation "The standard response."

role demo.signal: Dimensionless

inference signal_fit: Scalar[demo.signal]
  value 6
  noise gaussian(sigma := 1) assuming stat.g
  conditioned on standard_fit requires regime.standard

theory standard
  param amp: Dimensionless in [0, 10]
  def gain := 2

bridge standard_signal: standard -> demo.signal
  grants regime.standard
  => amp * gain

-- Replaces nothing the bridge reads: the bridge and its grant are inherited.
theory relabelled extends standard
  def note := 1

-- Replaces `gain`, which the bridge reads: the bridge still predicts, but no longer grants.
theory boosted extends standard
  def gain := 3

compare standard_fits: signal_fit ~ standard
  accept chi2 <= 1
  expect compared
  := by consistency_graph

compare relabelled_inherits: signal_fit ~ relabelled
  accept chi2 <= 1
  expect compared
  := by consistency_graph

compare boosted_must_grant_for_itself: signal_fit ~ boosted
  accept chi2 <= 1
  expect blocked incompatible_conditioning by regime.standard
  := by consistency_graph
```

Declare `grants regime.standard` on `boosted` itself and the comparison runs through the inherited bridge with the new `gain`.

## Automatic Graph Protections

Before running statistics, Plumb builds a unified dependency graph across all loaded modules and enforces three strict guards:

### 1. Structural Cycles (`P0330`)

Imports, `def`s, conventions, theories (including `extends`), bridges, reductions, observables, `derived from`, `invariant` claim targets, and `scope ... after` dependencies must form a DAG. Any loop — direct or spanning multiple files — is rejected at check time with `P0330`.

### 2. Circular Calibration (`CircularCalibration`)

You cannot test a theory or observable against data that already fed into the model side. Plumb traces every underlying **data leaf** (exact content SHA-256 + column for tables, or defining symbol origin for literal observables) on both the observed side and the model side. If they overlap (for example, comparing `cal_anchor` against a `prediction` or `bridge` derived from `cal_anchor`), Plumb refuses with `Blocked(CircularCalibration)`:

<!-- plumb:check -->
```plumb
assumption stat.cal_gaussian: StatisticalModel

role cal.flux: mag

measurement cal_anchor: Scalar[cal.flux]
  value 12 mag
  noise gaussian(sigma := 0.05 mag) assuming stat.cal_gaussian

prediction cal_self_model: Scalar[cal.flux]
  value 12 mag
  derived from cal_anchor

compare circular_calibration_refused: cal_anchor ~ cal_self_model
  accept chi2 <= 4
  expect blocked circular_calibration
  := by gaussian_ldlt
```

### 3. Aliased Data & Shared-Posterior Double Counting (`UnknownDatasetDependence`)

Two observables in a joint `compare obs_a, obs_b ~ theory` (or two inputs stacked into one observable) must not read the same underlying data leaf:

- Copying a JSON table to a second file name does not fool Plumb — data leaves are keyed by **content SHA-256**.
- Combining an upstream rung with a downstream summary derived from it (e.g., `shoes_2022_h0` alongside `ngc4258_maser`) is refused.
- Combining two published marginals from the **same posterior** (e.g., `planck_2018_h0` and `planck_2018_rd`, which both declare `derived from planck_2018_base_lcdm_posterior`) is refused so they can never be falsely treated as independent Gaussians.

## Indirect Contradictions & Minimal Conflict Cores (`consistency_graph`)

When testing a network of measurements against a multi-parameter theory over a compact parameter box (`at p in [lo, hi], ...`), `consistency_graph` checks whether **one single shared parameter point** satisfies all measurements simultaneously within the budget:

- **Feasible -> `Compared`:** Plumb finds and certifies a concrete witness point `(p_1, p_2, ...)` inside the box whose certified upper bound $\chi^2_{\text{hi}} \le \text{budget}$, and records the witness in the receipt's `measures`.
- **Infeasible -> `Conflict(CertifiedEnclosure)` + Minimal Conflict Core (MUS):** Using exact convex QP primal/dual lower bounds plus outward-rounded interval branch-and-bound, Plumb proves $\min_{\theta \in \text{box}} \chi^2(\theta) > \text{budget}$ everywhere in the box — and then runs deterministic deletion-based minimization (marginalizing the joint covariance cleanly onto principal submatrices) to isolate the **smallest subset of observables** that causes the contradiction, excluding innocent bystander anchors!
  - In `receipt.json`, the finding's `measures` record:
    - `conflict_core` — comma-separated list of observables in the minimal core
    - `conflict_core.size` — number of observables in the core
    - `conflict_core.minimal` — `"proved"` when minimality is certified
    - `conflict_core.assumptions` — comma-separated assumptions carried by the core
    - `chi2_min.lo` and `core.chi2_min.lo` — certified lower bounds proving $\chi^2 > \text{budget}$ everywhere in the box (branch-and-bound stops as soon as the lower bound certifies exceedance, so `chi2_min.lo` is a sound proof bound rather than necessarily the tight global minimum).

Here is a runnable example where `obs_x`, `obs_y`, and `obs_sum` form an indirect contradiction (forcing `x + y = 0` vs `x = 5, y = 5`) while `obs_bystander` is completely consistent — and Plumb isolates the exact 3-observable minimal conflict core (`conflict_core = "obs_x,obs_y,obs_sum"`):

<!-- plumb:check -->
```plumb
assumption stat.g: StatisticalModel

role demo.x: Dimensionless
role demo.y: Dimensionless
role demo.s: Dimensionless
role demo.b: Dimensionless

measurement obs_x: Scalar[demo.x]
  value 5
  noise gaussian(sigma := 1) assuming stat.g

measurement obs_y: Scalar[demo.y]
  value 5
  noise gaussian(sigma := 1) assuming stat.g

measurement obs_sum: Scalar[demo.s]
  value 0
  noise gaussian(sigma := 1) assuming stat.g

measurement obs_bystander: Scalar[demo.b]
  value 1
  noise gaussian(sigma := 1) assuming stat.g

theory linear_net
  param x: Dimensionless
  param y: Dimensionless
  param b: Dimensionless

bridge bx: linear_net -> demo.x
  => x

bridge by_: linear_net -> demo.y
  => y

bridge bs: linear_net -> demo.s
  => x + y

bridge bb: linear_net -> demo.b
  => b

compare indirect_tension: obs_x, obs_y, obs_sum, obs_bystander ~ linear_net
  at x in [-10, 10], y in [-10, 10], b in [-10, 10]
  accept chi2 <= 9
  expect conflict certified_enclosure
  := by consistency_graph
```
