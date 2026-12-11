# 4. Uncertainties, Biases & Selection

Every observable in Plumb carries an explicit affine forward model from physical truth to recorded numbers:

$$x = \mu + A\epsilon + S u + W \delta$$

- $\mu$ is the central value (after any deterministic `transform`).
- $A\epsilon$ is independent statistical noise (`noise gaussian(...)`).
- $S u$ are **shared Gaussian nuisances** (`nuisance` attached via `shared ... along ...`).
- $W \delta$ are **deterministic bounded systematics** (`bounded` attached inline or via top-level `shared ... along ...`, on an observation or on a theory's `predict`).

## Gaussian precision matrices

If a release supplies the inverse covariance $P$, declare `noise gaussian(precision = P)` with a matrix artifact. Its rows and columns follow the observation's axis order. For an untyped matrix, the numerical entry $P_{ij}$ is in the reciprocal product of the units of rows $i$ and $j$. For a common entry unit, an explicit annotation such as `Matrix[km^-2]` gives Plumb the scale to convert. A covariance matrix passed as `cov` reads its annotation the same way, so `Matrix[km^2]` entries convert to the observation's unit squared. A CSV or FITS covariance must already be in the observation's unit squared. Fit design and basis matrices and `correlated` cross covariances read entries as printed, so they refuse an element unit (`blocked unsupported`). The full matrix must be symmetric positive definite. Use a single Gaussian argument, `sigma`, `cov`, or `precision`.

For the full observation, Plumb scores the residual $r$ as $r^\top P r$. A row mask marginalizes the omitted rows. A linear fit uses the same precision for its residual and design columns, including when it emits a factor. Declare any additional shared Gaussian nuisances or bounded shifts separately, and use `includes` on the matrix artifact for any nuisance already represented by the published likelihood.

## Published centres and fixed covariates

A published centre or event count can be recorded with `value` alone. To score it statistically, declare the applicable uncertainty model. A shared or bounded term can supply the entire declared uncertainty. When a comparison reads a bare empirical centre on either side, including through a derived `value`, Plumb reports `blocked unspecified_uncertainty` and names the source. Adding Gaussian noise downstream leaves that source unresolved. When a definition transforms an observable, pass the observable as an argument, for example `value normalize(reading)`. This carries its uncertainty through the calculation.

When a scalar or vector is a fixed input for a particular test, state the premise at its declaration. For example, a test may use the tabulated ordinates of a published likelihood scan exactly as released.

<!-- plumb:check -->
```plumb
role scan.statistic: Dimensionless
assumption stat.use_printed_grid: StatisticalModel "Use q at the precision tabulated for this grid point."
inference released_ordinate: scan.statistic {
  value 2.71
  noise none assuming stat.use_printed_grid
}
measurement cutoff: scan.statistic {
  value 5.99
  noise published_limit(confidence = 0.95)
}
compare inside: cutoff ~ released_ordinate
  expect compared
  by exclusion_contour
```

The assumption appears in the comparison ledger. A noiseless theoretical prediction can still be written as a `prediction`. For a separate analysis that supplies a distribution for a published centre, declare the centre and its noise together in a new inference, name the model assumption, and record the original summary with `derived from`. This records provenance and leaves the original record available on its own terms.

## Two-sided published intervals

Use `published_interval` when a source supplies both scalar endpoints, the interval level, and its statistical construction. Express the endpoints in the observable's physical dimension and the level as a fraction strictly between zero and one. Give the construction a `StatisticalModel` name. For a confidence interval, describe how the source established coverage. For a credible interval, state its prior and posterior construction. A likelihood-profile quantile can be reported in the source's own terms. A quoted pair of asymmetric errors alone does not specify any of these constructions.

<!-- plumb:check -->
```plumb
role illustration.distance: m
assumption stat.illustrative_posterior: StatisticalModel "Illustrative central 90% credible interval from a posterior with a uniform prior on distance between 0 and 10 m."
inference released_distance: illustration.distance {
  noise published_interval(lower = 2 m, upper = 5 m, level = 0.9) assuming stat.illustrative_posterior
}
theory reference_distance {
  param d: m
  predict illustration.distance = d
}
compare upper_endpoint: released_distance ~ reference_distance
  at d = 5 m
  expect compared
  by exclusion_contour
```

A source may also supply a `value` within the interval. Both endpoints are included at their declared precision. The checker compares one scalar prediction with one published set. A bounded shift shared by the endpoints translates the entire interval coherently. Shared shifts on the prediction pool with those on the interval. In the receipt, `measures["interval"]` contains both endpoints under `lo` and `hi`. The measures `interval.level`, `contour.unit` and `relative_prediction` give the level, unit and prediction relative to those endpoint shifts. An entire predicted range inside the set gives `compared`, and a disjoint range gives `conflict`. Attainable bounded shifts on both sides of the membership decision give `systematics_limited`. Uncertified numerical overlap gives `unresolved`. Use a separate observation with a source-backed likelihood for Gaussian scoring or joint fits.

## Keep worst-case bounds separate from statistical covariance

A calibration drift bounded by $\pm 0.02\text{ mag}$ gives a range of possible
shifts. Put it in `bounded`. Plumb reports `P0312` if a Gaussian covariance
includes a bounded systematic.

Use `gaussian_ldlt` or `bounded_gaussian` for point comparisons (both evaluate
bounded shifts, with `bounded_gaussian` making the presence of worst-case bounds
explicit), and `consistency_graph` for parameter-box comparisons with bounded
shifts on observations or predictions. At a fixed
prediction, `bounded_gaussian` reports the following verdicts.

- `compared` means the budget holds throughout the allowed range of shifts.
- `conflict` means no allowed shift meets the budget.
- `systematics_limited` means the verdict depends on the shift. The finding
  names the relevant systematics in `limited_by`.

## Give shared biases one identity

Declare each shared `nuisance` or `bounded` systematic once. Imports and
aliases retain its identity.

- **When combining two measurements jointly (`compare obs_a, obs_b ~ theory`):**
  Shared Gaussian nuisances add the full rank-1 cross-covariance $\sigma^2 S S^T$ across both blocks (including off-diagonal terms!). Shared bounded systematics share one single $\delta$ coordinate across both observables.
- **When differencing two measurements (`inference diff ... value obs_b - obs_a` or `compare obs_b ~ obs_a`):**
  Their response vectors subtract! If both carry `shared zp_phot along 1` and `shared ceph_metal_sys along 1`, then $1 - 1 = 0$: **both shared systematics cancel completely and exactly**.

This runnable example uses two synthetic Cepheid magnitudes and locally declared biases to demonstrate pooling, exact cancellation and a `systematics_limited` result. The nuisance scales are chosen for the example.

<!-- plumb:check -->
```plumb
assumption calibration.synthetic_photometric_offset: CalibrationAndInstrument "Simulated shared magnitude zero-point."
assumption calibration.synthetic_metallicity_shift: CalibrationAndInstrument "Simulated shared abundance-related magnitude shift."
assumption stat.synthetic_cepheid_scatter: StatisticalModel "Simulated independent Gaussian magnitude errors."

nuisance zp_phot: mag ~ gaussian(sigma = 0.015 mag)
  assuming calibration.synthetic_photometric_offset, stat.synthetic_cepheid_scatter

bounded ceph_metal_sys: abs(delta) <= 0.020 mag
  assuming calibration.synthetic_metallicity_shift

roles ceph {
  anchor_mag: mag
  host_mag: mag
  delta_mag: mag
}

measurement anchor_ceph: ceph.anchor_mag = 12.583 +- 0.01 mag {
  assuming stat.synthetic_cepheid_scatter
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

measurement host_ceph: ceph.host_mag = 22.583 +- 0.01 mag {
  assuming stat.synthetic_cepheid_scatter
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

-- Taking the differential magnitude cancels BOTH zp_phot and ceph_metal_sys exactly!
inference delta_ceph: ceph.delta_mag {
  value host_ceph - anchor_ceph
}

theory ceph_model {
  param mu_anchor: mag
  param mu_host: mag
  param M_W: mag
  predict anchor_prediction {
    ceph.anchor_mag = mu_anchor + M_W
  }
  predict ceph.host_mag = mu_host + M_W
  predict ceph.delta_mag = mu_host - mu_anchor
}

-- 1. Coherent pooling: zp_phot pools across both rows, and ceph_metal_sys shares one box coordinate.
compare joint_pooled_passes: anchor_ceph, host_ceph ~ ceph_model
  at mu_anchor = 18.477 mag, mu_host = 28.477 mag, M_W = -5.894 mag
  accept chi2 <= 2
  expect compared
  by bounded_gaussian

-- 2. Exact cancellation: because both shared biases cancelled, plain gaussian_ldlt succeeds!
compare differential_cancels_biases: delta_ceph ~ ceph_model
  at mu_anchor = 18.477 mag, mu_host = 28.477 mag
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt

-- 3. Systematics-limited: shifting M_W by +0.03 mag makes the bounded systematic box straddle chi2 <= 4.
compare joint_systematics_limited: anchor_ceph, host_ceph ~ ceph_model
  at mu_anchor = 18.477 mag, mu_host = 28.477 mag, M_W = -5.864 mag
  accept chi2 <= 4
  expect systematics_limited
  by bounded_gaussian
```

## Count each nuisance once

Sometimes a published covariance matrix already marginalizes over a calibration nuisance. Declare that on the matrix artifact (and/or inside the JSON matrix's `"includes"` array):

```plumb
artifact cov_with_zp : Matrix from "data/sn.cov_full.json" axes sn_axes includes zp_cal
```

Plumb reports `P0315` if the observable also declares `shared zp_cal`.
A comparison with another observable affected by that nuisance can be
`blocked unknown_dataset_dependence` because the published covariance leaves
the cross-covariance unknown. To combine the observables, supply the
statistical covariance and declare the shared response on both.

## Use a likelihood that accounts for selection on outcomes

`select mask covariate <expr>` selects rows by an independent variable such
as redshift. `select truncate observed <expr>` selects by the measured outcome,
such as a magnitude cut. Plumb refuses with `blocked unconsumed_bias` when a
plain Gaussian comparison faces outcome truncation or a covariate mask reads
the measured outcome. Stage order matters. A shift applied before an
outcome cut may change which rows survive.

## Correlations between observations

Declare the cross-covariance when comparing two observations from a shared release or posterior.

```plumb
correlated cal_flow: sn_cal, sn_flow cov survey_cov assuming stat.joint_gaussian
```

The checker matches selected rows against the matrix axes by release and row ID. A full covariance must also agree with each observation's own statistical covariance on the rows it covers. The assembled joint statistical covariance must be positive definite. A repeated data row still blocks the comparison.

For two scalars, the covariance may be a quantity in the product of their units. A covariance between a speed per distance and a distance therefore has units of speed. Declare the source and conditioning premises of that covariance with `assuming`.

When comparing two observables directly, the residual is their difference. For scalars in one unit its statistical variance is $V_a+V_b-2C_{ab}$. For vectors, Plumb projects the joint covariance onto the row-by-row differences. A derived observable or pinned estimate that needs an unavailable transformed cross-covariance requires a joint analysis of the original observations.

A linear fit propagates the signed responses to each shared Gaussian nuisance
and bounded systematic into its emitted coordinates. The statistical
covariance stays separate. If the residuals also constrain a systematic, the
receipt lists its symbol in `residual_constrained_systematics`. A joint check
that shares this symbol needs the original observations in one fit.
