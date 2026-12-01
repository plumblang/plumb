# 3. The `.plumb` Language Reference

This is the complete syntax reference for `.plumb` modules.

## Lexical Rules & Comments

- Line comments start with `--` and run to the end of the line.
- Identifiers use ASCII letters, digits, and `_` (cannot start with a digit).
- Qualified names join identifiers with `.` (e.g., `ontology.cold_dark_matter`, `std.core.c`).
- Numbers support integers (`42`), decimals (`73.04`), and scientific notation (`6.67430e-11`). Use `inf` for infinity.
- Always write explicit `*` between a number and an identifier or function call (`2 * pi`, never `2 pi` — juxtaposition is rejected as `P0107`).
- Attach unit exponents directly to the unit (`2 kpc^2`), or parenthesize the whole quantity (`(2 kpc)^2`). Writing `2 kpc ^ 2` with spaces is rejected (`P0109`).

## Imports

Place `import` statements at the top of a file, before any declarations.

```plumb
-- Import everything exported by a module
import std.core
import std.cosmology.cmb_bao

-- Selective import (only specific names, with optional `as` alias)
import std.astronomy.cepheids (zp_phot, ceph_metal_sys as metal_sys)
```

Workspace modules resolve relative to the workspace root (e.g., `import helpers.models` loads `helpers/models.plumb`). Standard library modules always begin with `std.` and cannot be shadowed by workspace files.

Important notes on imports:
- Imports are **transitive** and **diamond-safe** (if module `C` imports `B` which imports `A`, `C` sees `A`'s exports, and importing both `A` and `B` deduplicates cleanly without `P0121`).
- Selective import lists (`import m (a, b as c)`) accept **unqualified identifiers only**. Use a full `import m` when importing dotted assumption names (such as `ontology.cold_dark_matter` or `stat.gaussian_errors`).
- Importing a module brings its declarations into scope without adding its `claim`/`compare` obligations to the importing module's receipt or coverage (upstream obligations referenced via `derived from` or `scope ... after` are evaluated strictly for gating).

## Built-In Units (Closed Table)

Plumb uses an **explicit closed unit table** so symbols like `m` (metre), `mag` (magnitude), `Mpc` (megaparsec), and `MHz` (megahertz) never collide. Automatic SI prefixes (like `cm`, `mm`, `nm`, `ms`) are **not** implicitly synthesized — express them in terms of the units below (e.g., `1e-3 s` or `1e-2 m`).

| Dimension | Allowed unit symbols |
| --- | --- |
| Dimensionless | `1` (use `Dimensionless` in type annotations) |
| Length | `m`, `km`, `um`, `AU`, `pc`, `kpc`, `Mpc`, `l_Pl` |
| Time | `s`, `d` (86400 s), `yr` (Julian year, 31557600 s) |
| Frequency | `Hz`, `MHz`, `GHz` |
| Mass | `kg` |
| Energy | `J`, `eV`, `MeV`, `GeV`, `TeV` |
| Magnitude | `mag` |
| Temperature | `K` |
| Angle | `arcsec`, `mas`, `uas` |

Compound units combine symbols with `*`, `/`, and integer powers `^n`: e.g., `km/s/Mpc`, `kg*m^2/s`, `m^3/kg/s^2`, `m/s^2`.

## Declarations

### `convention` — Exact Adopted Constants

```plumb
convention c    : m/s := 299792458 m/s "SI 2019 exact definition"
convention H100 : km/s/Mpc := 100 km/s/Mpc "Reference Hubble scale"
```

Conventions are exact point values (no uncertainty propagated). For empirical physical constants with uncertainties, use `measurement` (like `m_e_codata2022` and `G_codata2022` in `std.core`).

### `assumption` — Typed Epistemic Premises

Every assumption must declare one of five exact kinds:
- `PhysicalOntology` — postulates physical entities or couplings (forbidden on raw `measurement`!)
- `RegimeApproximation` — validity regime (flat FLRW, weak field, low redshift, etc.)
- `CalibrationAndInstrument` — telescope/detector/anchor calibration model
- `StatisticalModel` — likelihood or error distribution assumption
- `MathematicalPremise` — mathematical regularity or remainder premise

```plumb
assumption ontology.cold_dark_matter   : PhysicalOntology "Pressureless cold dark matter."
assumption regime.low_z_cosmography    : RegimeApproximation
assumption calibration.hst_wfc3        : CalibrationAndInstrument
assumption stat.gaussian_errors        : StatisticalModel
assumption math.smooth_integrand       : MathematicalPremise
```

### `artifact` — External Raw Data Files

External data files are declared by path relative to the workspace root (or `std/` for standard-library modules). Exact-byte SHA-256 digests are stored in `plumb.lock` via `plumb lock`, never inline.

```plumb
artifact my_axes  : Axes   from "data/my.axes.json"   rows 3
artifact my_table : Table  from "data/my.table.json"  axes my_axes rows 3
artifact my_cov   : Matrix from "data/my.cov.json"    axes my_axes
-- Optional: declare nuisances already baked into a covariance matrix:
artifact full_cov : Matrix from "data/full.cov.json"  axes my_axes includes zp_cal
-- Optional: Lean 4 certificate artifact:
artifact my_cert  : LeanCertificate from "certs/proof.json"
```

#### Strict JSON Schemas for Data Artifacts

All JSON artifacts reject duplicate keys and unknown fields. **All numeric entries in tables and matrices must be quoted decimal or rational strings** (e.g., `"0.3473"`, `"1/4"`) so exact rational parsing suffers zero floating-point drift. Both `Table` and `Matrix` must set `axis_manifest_sha256` to the exact SHA-256 hex digest of the referenced `Axes` file (compute it with `sha256sum data/my.axes.json`, then run `plumb lock <dir>`).

**1. `Axes` (`plumb.axis_manifest/v0`):**
```json
{
  "schema_version": "plumb.axis_manifest/v0",
  "id": "demo_3",
  "items": [
    {"id": "r1", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.1"},
    {"id": "r2", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.2"},
    {"id": "r3", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.3"}
  ]
}
```
Two fields connect a row to the model side:
- `"role"` names a **declared `role`** (see below). Write its full dotted path (`"demo.flux"`). A bare name without a dot (`"flux"`, `"Flux"`) is also accepted when it is the last segment of exactly one declared role, compared without regard to ASCII case. A row whose role is not declared, or whose bare name fits several declared roles, is `P0302`; a role whose dimension differs from the observable's unit is `P0301`.
- `"coordinate"` (`"z=0.1"`) supplies the row's coordinate: the name before `=` (`z`) is the variable a bridge arm binds (`| demo.flux, z => ...`).

**2. `Table` (`plumb.table/v0`):**
```json
{
  "schema_version": "plumb.table/v0",
  "id": "demo_values",
  "axis_manifest_sha256": "<exact sha256 hex of demo.axes.json>",
  "columns": ["z", "m_B"],
  "rows": [
    {"label": "r1", "values": {"z": "0.1", "m_B": "18.50"}},
    {"label": "r2", "values": {"z": "0.2", "m_B": "20.10"}},
    {"label": "r3", "values": {"z": "0.3", "m_B": "21.05"}}
  ]
}
```

**3. `Matrix` (`plumb.matrix/v0`):**
```json
{
  "schema_version": "plumb.matrix/v0",
  "id": "demo_cov",
  "axis_manifest_sha256": "<exact sha256 hex of demo.axes.json>",
  "labels": ["r1", "r2", "r3"],
  "includes": [],
  "entries": [
    ["0.01", "0.002", "0.002"],
    ["0.002", "0.01", "0.002"],
    ["0.002", "0.002", "0.01"]
  ]
}
```

### Inline `table` — Small Tables Directly in `.plumb`

For small symbolic or exact rational tables (e.g., particle quantum numbers), you can declare an inline `table`:

```plumb
table sm_generation (name, mult, Y)
  | Q_L, 6,  1/6
  | u_R, 3, -2/3
  | d_R, 3,  1/3
  | L_L, 2, -1/2
  | e_R, 1,  1
```

### `role` — What a Quantity Is

A `role` is the declared identity of a measurable quantity: a dotted name, a unit (or `Dimensionless`), and an optional description. Observables record a role, and bridges and reductions produce one. Units alone never identify a quantity — $D_M/r_d$ and $D_H/r_d$ are both pure numbers — so every role must be declared before anything uses it (`P0120` otherwise).

```plumb
role cosmo.hubble_constant : km/s/Mpc "Present-day expansion rate H0."
role bao.d_m_over_r_d      : Dimensionless
```

Roles are imported like any other declaration, and an imported role keeps one identity under every name it is reached by. `std` declares the roles its records use (see `plumb doc std`); declare your own for anything else.

### `nuisance` and Top-Level `bounded`

```plumb
-- Shared Gaussian statistical nuisance (can be attached via `shared` to multiple observables)
nuisance zp_phot : mag ~ gaussian(sigma := 0.015 mag)
  assuming calibration.hst_wfc3, stat.gaussian_errors

-- Shared deterministic worst-case bound (NEVER added in quadrature to covariance)
bounded ceph_metal_sys : abs(delta) <= 0.020 mag
  assuming calibration.cepheid_metallicity
```

### `measurement`, `inference`, and `prediction`

All three declare observables with shape `Scalar[<role>]`, `Scalar[<role>, <unit>]`, or `Vector[<axes_artifact>, <unit>]`:

- `Scalar[<role>]` takes its unit from the declared role. `Scalar[<role>, <unit>]` states the unit, which may be any unit of the role's dimension (a `Mpc` role recorded in `kpc`); another dimension is `P0301`.
- `Vector[<axes_artifact>, <unit>]` has one row per item of the axis manifest, and every row names its own declared role.

- **`measurement`**: Raw empirical data. **Cannot** carry `PhysicalOntology` assumptions (`P0322`).
- **`inference`**: Model-conditioned or derived summary. **May** carry `PhysicalOntology` via `conditioned on ... requires ...`.
- **`prediction`**: Benchmark or synthetic prediction. **Must** declare `derived from ...` (`P0321`).

Available stages inside an observable block (order matters — it is the forward model from physical truth to recorded data):

```plumb
inference example_obs : Vector[my_axes, mag]
  value          my_table["m_B"]
  transform      x => x - 0.012 mag
  shared         zp_phot along ones
  shared         ceph_metal_sys along 1
  bounded        local_dust : abs(delta) <= 0.02 mag along my_table["dust"]
  noise          gaussian(cov := my_cov) assuming stat.gaussian_errors
  select         mask covariate my_table["z"] > 0.05
  derived from   upstream_anchor
  conditioned on fiducial_fit requires ontology.cold_dark_matter, regime.near_fiducial
    valid when abs(predicted / fiducial - 1) <= 0.1
  assuming       calibration.hst_wfc3
```

Key stage notes:
- `noise` supports `gaussian(sigma := <expr>)`, `gaussian(cov := <matrix>)`, `published_limit(confidence := <p>)`, and `postselected(efficiency := <eta>)`.
- `select` supports:
  - `select mask covariate <pred>` — ignorable selection on independent covariates (e.g., `my_table["z"] > 0.05`).
  - `select truncate observed <pred>` — non-ignorable outcome selection (e.g., `select truncate observed x < 24.5 mag`, where `x` is the implicit variable denoting the current observed value at that stage, or a table column like `my_table["m_B"] < 24.5 mag`).
- **Stage order:** `transform`, `bounded`, and `select` are applied in declared order (for example, placing `transform x => x - 0.012 mag` before vs after `select truncate observed x < 24.5 mag` changes which rows survive, and a `transform` after a `bounded` stage scales that systematic!). `noise` and `shared` Gaussian nuisances commute in the pooled covariance.
- A **lineage-only** `inference` (no `value` stage) can represent a shared posterior origin (like `planck_2018_base_lcdm_posterior` in `std.cosmology.cmb_bao`) so downstream marginals (`planck_2018_h0`, `planck_2018_rd`) share a common `derived from` parent and cannot be combined as independent Gaussians.

### `def` — Pure Functions & Expressions

```plumb
def E_flat (z : Dimensionless) (Omega_m : Dimensionless) : Dimensionless :=
  sqrt(1 + Omega_m * ((1 + z)^3 - 1))

def I_flat (z : Dimensionless) (Omega_m : Dimensionless) : Dimensionless :=
  integral(u in range(0, z), 1 / E_flat(u, Omega_m))
```

Supported expression forms:
- Arithmetic: `+`, `-`, `*`, `/`, `^`, unary `-`
- Comparisons & logic: `==`, `!=`, `<`, `<=`, `>`, `>=`, `and`, `or`, `not`
- Built-in constants & math: `pi`, `inf`, `ones`, `sqrt(x)`, `abs(x)`, `exp(x)`, `ln(x)`, `log10(x)`
- Indexing: `my_table["col_name"]`
- Binders & aggregations: `integral(u in range(a, b), body)`, `sum(row in my_table, body)`, `prod(...)`, `let x := e1 in e2`, `if cond then e1 else e2`

Circular functions take an angle. For example, `sin(90 deg)` is exactly `1`, and one degree equals 3600 arcseconds. `tan(a)` requires an angle range free of poles. The principal inverse functions `asin`, `acos`, and `atan` return angles. The hyperbolic functions `sinh`, `cosh`, and `tanh` take and return dimensionless values.

Use `deriv(x, e)` for a partial derivative with respect to an independent scalar coordinate. Its unit is the unit of `e` divided by the unit of `x`. For example, `deriv(a, sin(a)) * 1 rad` equals `cos(a)`. A derivative at a pole, a domain hole, or an unresolved branch boundary cannot be certified.

### `theory` — Parameters, Grants, Definitions, and `extends`

```plumb
theory flat_lcdm
  param H0      : km/s/Mpc in [50 km/s/Mpc, 90 km/s/Mpc]
  param Omega_m : Dimensionless
  param r_d     : Mpc
  grants ontology.cold_dark_matter, regime.flat_lcdm_background
  def H_at (z : Dimensionless) : km/s/Mpc := H0 * E_flat(z, Omega_m)
```

- `param <name> : <type> [in [<lo>, <hi>]]` declares a free parameter. The optional `in [lo, hi]` is its **default box**: a `consistency_graph` comparison that does not bind the parameter in `at` searches that box (and records it on the ledger as a premise the theory introduced). An explicit `at` binding replaces it.
- `grants <assumption>, ...` lists the premises the theory itself vouches for.
- `def` members are functions and constants of the theory.

A theory may **extend** another:

```plumb
theory early_shift extends flat_lcdm
  param eps : Dimensionless in [0, 0.1]
  grants ontology.cand.early_shift
  def H_at (z : Dimensionless) : km/s/Mpc := (1 + eps) * H0 * E_flat(z, Omega_m)
```

The child inherits the parent's parameters, defs, grants, and bridges. A member the child declares replaces the inherited member of that name (a `def` may replace a `param` and the reverse) and must keep its argument count and dimension (`P0301`). Inheritance is closed under its consequences:

- An inherited bridge is evaluated **in the child**: it reads the child's members, including the ones the child replaced.
- If the child replaces anything an inherited bridge reads, that bridge still predicts, but it **no longer grants** what it granted for the parent. The child must grant those premises itself, or the comparison is refused with `IncompatibleConditioning`. Redeclaring a parameter with the same type (to narrow its default box) replaces nothing.
- If the child declares its own bridge onto a role, the parent's bridge — and its grants — are not inherited for that role.
- `extends` chains must not cycle (`P0330`).

### `bridge` — From a Theory to Roles

A bridge states what a theory predicts for one or more **roles**. It never names a dataset: every observable that records one of its roles is predicted by it.

```plumb
-- One role: `=> body` is the whole bridge.
bridge lcdm_h0 : flat_lcdm -> cosmo.hubble_constant
  grants regime.low_z_cosmography
  => H0

-- Several roles: one `|` arm per role, with optional row binders (here the coordinate `z`).
bridge lcdm_bao : flat_lcdm -> bao.d_m_over_r_d, bao.d_h_over_r_d, bao.d_v_over_r_d
  grants regime.template_near_fiducial
  | bao.d_m_over_r_d, z => c * I_flat(z, Omega_m) / (H0 * r_d)
  | bao.d_h_over_r_d, z => c / (H0 * E_flat(z, Omega_m) * r_d)
  | bao.d_v_over_r_d, z => (z * d_m_over_r_d(z)^2 * d_h_over_r_d(z))^(1/3)
```

- Every target is a declared role, every arm is labelled with one target (by its full path or its last segment), and every target has exactly one arm (`P0302`, `P0121`).
- An arm's body has the dimension of its role (`P0301`).
- A binder takes the row's coordinate of the same name (a lone binder takes the row's only coordinate); any other binder takes the `at` binding of that name.
- An arm may read a sibling role by its last segment or full path, as a value or applied to binders (`d_m_over_r_d(z)`). A binder or theory parameter of the same name takes precedence; write the full path to read the role.
- **`grants` on a bridge are scoped to the bridge.** They satisfy `conditioned on ... requires` and enter the ledger only for a comparison that evaluates the bridge. A comparison of two `cosmo.hubble_constant` records never inherits what the BAO bridge grants.

### `reduction` — Reviewed Role-to-Role Maps

A reduction derives roles from other roles, independent of any theory:

```plumb
reduction rd_from_delta_neff : (particle.delta_neff) -> cosmo.drag_horizon
  grants ontology.standard_bbn_recombination
  => 147.09 Mpc * (1 - 0.0165 * delta_neff)

reduction product_from_background : (cosmo.hubble_constant, cosmo.drag_horizon) -> cosmo.h0_rd, cosmo.rd_over_h0
  | cosmo.h0_rd      => hubble_constant * drag_horizon
  | cosmo.rd_over_h0 => drag_horizon / hubble_constant
```

Inside an arm each input role is in scope by its last segment or full path (and applied to binders when the role's producer takes them). Arms follow the same rules as bridge arms.

Reductions compose automatically. When a comparison needs a role that **no bridge of the theory targets** (including inherited bridges), Plumb looks for a reduction onto that role whose every input the theory can produce — through its bridges or through further reductions, at most six reductions deep. The grants of every reduction on the chain join the ledger and count for conditioning, and the finding's `bridge_id` records the chain, for example `product_from_background(lcdm_h0,rd_from_delta_neff(lcdm_neff))`.

- A bridge of the theory always outranks a reduction.
- No chain: `Blocked(MissingBridge)`. Two chains (two bridges of the same theory onto the role, or two reductions that both reach it): `Blocked(AmbiguousBridge)` — Plumb never picks one for you.
- Reductions must not form a cycle (`P0330`).

### `condition`

```plumb
-- Condition defines a reusable correspondence requirement over any theory `T : Theory`
condition weak_field_limit (T : Theory) (delta : Dimensionless) :=
  forall x in (0, delta], 0 <= T.support_ratio(x) - 1 <= (1 - delta)^(-1/2) - 1
```

### `claim` and `compare`

**`claim`** verifies pure mathematical, symbolic, quadrature, scaling, or Lean-certified statements:

```plumb
claim scaling_degeneracy :
  forall s in (0, inf), invariant lcdm_bao under (H0, r_d) -> (s * H0, r_d / s)
  expect conditional_result
  := by exact_scaling

claim my_identity : 1 + 1 == 2
  expect conditional_result
  := by exact_rational
```

Claims can also test theory-condition correspondence (`T supports cond(...)` / `T conflicts cond(...)`), supply explicit `witness x := ...`, and declare `assuming ...`.

**`compare`** tests one or more observables against a model: a `theory` (each observed role is produced by the theory's one bridge onto it, or by a chain of reductions), a `bridge` named explicitly (which must target every observed role), another observable `obs1 ~ obs2`, or a `condition`:

```plumb
-- Point evaluation with exact `at` bindings
compare single_point : obs_a ~ my_theory
  at     H0 := 70 km/s/Mpc, Omega_m := 0.3
  accept chi2 <= 16
  expect compared
  := by gaussian_ldlt

-- Joint multi-observable consistency over a compact parameter BOX (`in [lo, hi]`)
compare network_check : obs_a, obs_b, obs_c ~ my_theory
  at     H0 in [60 km/s/Mpc, 80 km/s/Mpc], r_d in [140 Mpc, 155 Mpc], Omega_m := 0.3
  accept chi2 <= 25
  expect compared
  := by consistency_graph
```

Supported `accept` budgets include `chi2 <= B`, `chi2 < B`, `abs(pull) <= B`, `abs(z) <= B` (and reversed forms like `B >= chi2`). Always supply a dimensionless budget; dimensional budgets are refused.

Notes on `compare` bindings and multi-observable comparisons:
- `at` only needs to bind parameters the evaluated arms actually read. Under `consistency_graph`, a parameter left unbound takes the default box its theory declares (`param ... in [lo, hi]`).
- A comparison against a theory resolves each observed role separately, so the observables may record distinct roles and units, and several observables of one role share one bridge (under `gaussian_ldlt`, `bounded_gaussian`, and `consistency_graph`).
- Naming a bridge as the model selects that bridge even when its theory has another bridge onto the same role.
- Run `plumb fmt <file>...` (accepts one or more `.plumb` files) to normalize spacing (`name: Type`, single spaces, multi-line `artifact` pins) and exact rational decimals (e.g., `18.480` -> `18.48`) into canonical Plumb style.

### `scope` — Grouping, Sequential Gating (`after`), and `open` Phenomena

```plumb
scope hubble_audit
  obligation first_check
  obligation second_check after first_check
  open cluster_lensing "Not yet catalogued in this workspace."
```

If `first_check` does not pass (`Blocked`, `Conflict`, `NonIdentifiable`, `Unresolved`, etc.), `second_check` is automatically gated as `Blocked(BlockedByUpstream)`.

A referee can freeze an observation and its acceptance budget before selecting a theory. A block can depend on a structural claim or another block in the same scope. In a multi-observation block, `obs.chi2` names the score for that observation and `chi2` names the joint score.

```plumb
scope distance_tests
  obligation anchor: local_distance accept chi2 <= 9
  obligation pair: local_distance, distant_distance
    accept local_distance.chi2 <= 9, distant_distance.chi2 <= 4, chi2 <= 10
    after anchor
```
