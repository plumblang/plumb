# 5. Stacking Modules, Lineage & Indirect Contradictions

Plumb is built so scientific knowledge stacks cleanly across modules — just like theorems stack in a proof assistant.

## Compositional Stacking Across Modules

A module can import verified upstream modules, reuse their constants, formulas, assumptions, shared systematics, and observables, and stack new derived observables or comparisons on top:

- **Affine observable stacking:** Write `value obs_b - obs_a` or `value 2 * obs_a + obs_b`. Plumb automatically propagates noise covariances, pools or cancels shared nuisances and bounded systematics, and inherits every upstream assumption and `valid when` premise.
- **Explicit lineage (`derived from`):** When a published summary (like SH0ES `shoes_2022_h0`) was inferred from earlier rungs (`shoes_2022_mb0`, `shoes_hubble_flow_aB`, `ngc4258_maser`, `lmc_deb`), declare `derived from ...`. Plumb transitively collects every upstream assumption into the finding's assumption ledger (`assumptions`) and blocks downstream checks if an upstream check failed or was blocked.
- **Conditioning.** To compare against a conditioned inference, satisfy every premise in `requires` through the theory's `assume`, an evaluated prediction's `assuming`, or an evaluated rule's `grants`. Otherwise the result is `blocked incompatible_conditioning`. Plumb checks `valid when` row by row and over the full parameter box in `consistency_graph`. It reports `domain_violation` if it cannot certify the predicate.

## Roles Connect Models to Data

A theory's prediction applies to every record of the role it targets. Declare a new record with that role to compare it against the same theory.

### Chaining rules to reach a role

Plumb can chain up to six rules from the roles a theory predicts to the role a check needs. The ledger includes each applied rule's `grants`, and `bridge_id` records the chain. Here two rules derive the product $H_0 r_d$ from the expansion rate and excess radiation.

<!-- plumb:check -->
```plumb
assumption stat.g: statistical
assumption ontology.recomb: ontology "Standard recombination history."
assumption regime.background: regime "Flat background expansion."

role particle.delta_neff: Dimensionless
role early.drag_horizon: Mpc
role early.rate: km/s/Mpc
role early.rate_times_drag: km/s

inference product_fit: early.rate_times_drag = 10187.1 +- 10 km/s {
  assuming stat.g
  conditioned on background_fit requires ontology.recomb, regime.background
}

theory early_universe {
  param H0: km/s/Mpc
  param dneff in [0, 2]
  predict early.rate = H0
  predict particle.delta_neff = dneff
}

rule drag_from_neff: (particle.delta_neff) -> early.drag_horizon
  grants ontology.recomb
  = 147 Mpc * (1 - delta_neff / 100)

rule product_from_background: (early.rate, early.drag_horizon) -> early.rate_times_drag
  grants regime.background
  = rate * drag_horizon

-- No prediction targets `early.rate_times_drag`: the chain is composed, and `dneff` takes its declared box.
compare product_through_rules: product_fit ~ early_universe
  at H0 = 70 km/s/Mpc
  accept chi2 <= 4
  expect compared
  by consistency_graph

-- Three or more extra species shorten the ruler too far for any point of the box.
compare product_excludes_large_neff: product_fit ~ early_universe
  at H0 = 70 km/s/Mpc, dneff in [3, 5]
  accept chi2 <= 4
  expect conflict certified_enclosure
  by consistency_graph
```

A prediction of the theory always outranks a rule; two rules that both reach the role are refused as `ambiguous_bridge`, and a cycle of rules is `P0330`.

### How changes to a theory affect inherited predictions

`theory Child extends Parent` inherits parameters, definitions, assumptions, and predictions. Use `override param`, `override def` or `override predict` to replace a member or role. An inherited prediction reads the child's version of each member. Replacing a dependency clears its inherited `assuming` premises. Narrowing a parameter box with the same type and backend preserves them.

<!-- plumb:check -->
```plumb
assumption stat.g: statistical
assumption regime.standard: regime "The standard response."

role demo.signal: Dimensionless

inference signal_fit: demo.signal = 6 +- 1 {
  assuming stat.g
  conditioned on standard_fit requires regime.standard
}

theory standard {
  param amp in [0, 10]
  def gain = 2
  predict demo.signal = amp * gain
    assuming regime.standard
}

-- Replaces nothing the prediction reads: the prediction and its grant are inherited.
theory relabelled extends standard {
  def note = 1
}

-- Replaces `gain`, which the prediction reads: the prediction still predicts, but no longer grants.
theory boosted extends standard {
  override def gain = 3
}

compare standard_fits: signal_fit ~ standard
  accept chi2 <= 1
  expect compared
  by consistency_graph

compare relabelled_inherits: signal_fit ~ relabelled
  accept chi2 <= 1
  expect compared
  by consistency_graph

compare boosted_must_grant_for_itself: signal_fit ~ boosted
  accept chi2 <= 1
  expect blocked incompatible_conditioning from regime.standard
  by consistency_graph
```

Declare `assume regime.standard` inside `boosted` to run the comparison with the inherited prediction and the new `gain`.

### When a calibration depends on the tested range

Suppose a unity-gain amplifier has been calibrated for inputs up to 1 V. The reading below is compatible with the linear prediction at 0.8 V. What happens when we extend the input range to 2 V?

<!-- plumb:check -->
```plumb
assumption regime.linear: regime "The amplifier stays linear over the calibrated input range."

role bench.output: V

inference calibrated: bench.output = 0.8 +- 0.1 V {
  conditioned on linear_response requires regime.linear
}

theory amplifier {
  param ceiling in [0, 1] V
  param input in [0, 2] V
  where input <= amplifier.ceiling
}

theory calibrated_range extends amplifier {
  override def ceiling = 1 V
  predict bench.output = input
    assuming regime.linear
}

theory extended_range extends calibrated_range {
  override def ceiling = 2 V
}

compare within_range: calibrated ~ calibrated_range
  accept chi2 <= 1
  expect compared
  by consistency_graph

compare missing_calibration: calibrated ~ extended_range
  accept chi2 <= 1
  expect blocked incompatible_conditioning from regime.linear
  by consistency_graph
```

The formula `output = input` stays the same. The inherited `where` clause now permits inputs above 1 V. Even the qualified name `amplifier.ceiling` reads the value supplied by the selected theory. The second comparison needs evidence for linearity over the wider range or a measurement that can be used without that premise.

### Reusing a prediction with a different instrument offset

This toy distance-modulus check uses a shared calibration bundle and a reusable offset prediction. The alternate theory still predicts the observed modulus after withdrawing the original reduction's compression premise. The compressed observation requires that premise to be usable.

<!-- plumb:check -->
```plumb
assumption calibration.zero_point: calibration
assumption regime.compressed: regime
assumptions compressed_fit = calibration.zero_point, regime.compressed

role survey.modulus: mag
inference compressed_modulus: survey.modulus = 40 +- 1 mag {
  conditioned on compression requires compressed_fit
}

mixin instrument_offset {
  param offset in [-1, 1] mag
  predict survey.modulus = base_modulus + offset
    assuming calibration.zero_point
}

theory calibrated {
  def base_modulus = 40 mag
  assume regime.compressed
  include instrument_offset
}

theory alternate extends calibrated { relax regime.compressed }

compare with_compression: compressed_modulus ~ calibrated
  at offset = 0 mag
  accept chi2 <= 4
  expect compared
  by gaussian_ldlt

compare without_compression: compressed_modulus ~ alternate
  at offset = 0 mag
  accept chi2 <= 4
  expect blocked incompatible_conditioning from regime.compressed
  by gaussian_ldlt
```

## Build a derivation tower across files

A new model rarely fits in one file. Split it into a tower of modules, each importing the one below, and keep every link checked:

- `action.plumb` states the model: its ontology, its defining functions, and the mathematical and numerical premises the later steps rely on, each with `states <proposition>`.
- `background.plumb` proves those premises with claims using `discharges`, and builds the derived quantities.
- `perturbations.plumb` builds the next layer on the background, with its own numerical premises and proofs.
- `audit.plumb` declares the theory, assumes the premises it uses, and audits it against a scope. A tower can end in several audits, one per scope.

In `examples/cosmology/derivation_tower/`, `perturbations.plumb` bounds the matter-era series remainder and certifies a growth-rate surrogate with `ode_residual`. The Lean project in `formal/` proves the matter-era fixed-point premise from `action.plumb` (`by lean theorem Growth.matter_era_attractor from lake "cosmology/derivation_tower/formal" module Growth`). `audit.plumb` audits the background against lens time delays. `growth_audit.plumb` uses the DESI DR1 and DES Y6 data and budgets from `std.cosmology.growth`, with a bounded numerical shift in the DESI residual.

Imports resolve from the workspace root: the folder holding `plumb.lock`, or the entry file's folder when there is none. The tower in `examples/cosmology/derivation_tower/` sits under the examples lockfile, so `background.plumb` starts with `import cosmology.derivation_tower.action`; in a standalone folder it would be `import action`.

```plumb
-- action.plumb
def rvm_e2(z, om, nu) = 1 + om / (1 - nu) * ((1 + z)^(3 * (1 - nu)) - 1)

assumption math.cand.rvm_expansion_positive: mathematical "E^2 stays positive on the redshift range and parameter box, so H(z) is real."
  states forall z in [0, 2], forall om in [0.2, 0.4], forall nu in [-0.01, 0.01], rvm_e2(z, om, nu) > 0
```

```plumb
-- background.plumb
import cosmology.derivation_tower.action

claim rvm_expansion_positive discharges math.cand.rvm_expansion_positive
  by interval_enclosure
```

`plumb axioms audit.plumb` then lists the premise under `discharged`, with the claim and checker that proved it, and the receipt's `axiom_summary` counts it as discharged. Declaring a premise and its proof in different files changes nothing else. Plumb schedules the proof before every check that uses the premise. If the proof fails or is unresolved, the premise stays an open premise and `plumb goals` suggests the checkers that could discharge it.

A claim without its own proposition proves the one premise it discharges, read in the premise's module. A claim with a proposition must state the same proposition as each premise it discharges (`P0207`). Each premise has exactly one discharging claim (`P0121`), and only a `mathematical` or `numerical` premise can be discharged. A `by lean` claim discharges in the same way. A premise declared in the standard library can only be discharged inside the standard library (`P0207`). Under audit, a candidate's claim can discharge only the candidate's own premises (`P0342`). A discharged candidate premise is proved, but it does not gain authority over the scope's conditioning. Only the scope's `allow` list gives a candidate premise that authority.

Data products stack across files in the same way. A `fit` in one module can `pin` a coordinate emitted by a `fit` in an imported module. The downstream `valid` range must lie inside the upstream one (`blocked domain_violation` otherwise). A `rule` in one module grants its premises to any comparison that applies it. Under audit, the candidate side of the tower may declare only theories, mixins, definitions, predictions, claims and assumptions. Rules, fits and observations come from the scope's modules (`P0342`), so a candidate cannot build its own bridge or data reduction.

When a theory drops a premise that a summary observation requires, a `supersedes` route can send the check to a deeper observation. If that deeper observation needs the same dropped premise, the route continues to the next tier. The `broken_premise` goal names the observations of the deepest tier reached in `promotion_targets` and lists the chain in its summary, for example `summary -> middle -> raw`. Observations that a scope's replacement budget runs together form one tier, written `raw + calibration`, and the goal asks you to test against them together. If two observations supersede the same tier and no replacement budget runs them together, the goal stops there and names them. A route that loops back is refused as `P0330`.

## Avoid circular dependencies and repeated data

### Keep dependencies acyclic

Imports, definitions, theories, mixins, assumption bundles, rules, lineage,
check prerequisites, `supersedes` routes and `share witness with` links
must have a starting point. A loop within or across files produces `P0330`.

### Test against independent data

If a prediction draws on the same data as the observation it is tested
against, the comparison is `blocked circular_calibration`. In this example,
`cal_self_model` is derived from `cal_anchor`:

<!-- plumb:check -->
```plumb
assumption stat.cal_gaussian: statistical

role cal.flux: mag

measurement cal_anchor: cal.flux = 12 +- 0.05 mag
  assuming stat.cal_gaussian

benchmark cal_self_model: cal.flux {
  value 12 mag
  derived from cal_anchor
}

compare circular_calibration_refused: cal_anchor ~ cal_self_model
  accept chi2 <= 4
  expect blocked circular_calibration
  by gaussian_ldlt
```

The same rule applies to a named measured value. For example, the
Cassini inference uses `cassini_offset` as its centre. Predicting either
`cassini_gamma` or `cassini_offset` against that inference is circular.
Renaming the import, applying a function, or fixing a parameter to the
centre carries the dependency through. A null prediction of zero is an
independent test.

Use the observable itself when a calculation needs its uncertainty.
Subtracting `cassini_offset` from `cassini_gamma` would remove the observed
centre while retaining the original variance. Plumb refuses that comparison.
Subtracting the observable from itself cancels the shared noise too, leaving
no positive variance for a Gaussian score.

The centre and the endpoints of a published interval carry the source's
lineage and premises. Two different summaries of the same fit can therefore
be circular even if they have different names and numerical values. A
calculation that reads only a centre in place of an independent noisy input
is blocked with `unspecified_uncertainty`. If an analysis genuinely conditions
on a fixed input, declare the observable with `noise none assuming` and state
the statistical premise. Use that observable in the calculation.

For a sensitivity test at a measured centre or a first-order expansion,
name the centre and state which input you hold fixed.

<!-- plumb:check -->
```plumb
role lab.reading: Dimensionless
def calibration_centre = 4
measurement calibration_run: lab.reading = calibration_centre +- 1
assumption stat.nominal: statistical
    "Condition on the calibration centre for this sensitivity test."
def nominal = calibration_centre fixed from calibration_run assuming stat.nominal
measurement holdout: lab.reading = 5 +- 1
theory calibrated {
  predict lab.reading = nominal
}
compare independent: holdout ~ calibrated
  accept chi2 <= 9
  expect compared
  by gaussian_ldlt
compare reused: calibration_run ~ calibrated
  accept chi2 <= 9
  expect blocked circular_calibration
  by gaussian_ldlt
```

Only the holdout error contributes to the first score. The result is
conditional on `stat.nominal`. The reference must alias the definition
that supplies the untransformed scalar centre. It inherits the source's
lineage and premises. For a first-order prediction, use the observable
for the fluctuating operand and the fixed alias for the expansion point.
For example, the linearization of a square is
`nominal^2 + 2 * nominal * (calibration_run - nominal)`. At the measured
centre its derivative with respect to the fixed expansion point vanishes.
Plumb checks that cancellation symbolically before allowing both readings
in the same value. The statistical premise still has to justify the
linear approximation over the range of interest.

Subtracting `nominal` alone from `calibration_run` would keep a spurious
variance. Plumb refuses this reuse in either order of comparison, including
through fit outputs and pins. Use the observable on both paths when the
same measurement fluctuates on both paths. An exact cancellation can then
leave a singular covariance, which cannot support a Gaussian score.

Use `convention` for an exact reference such as a unit conversion.
Sharing the conversion or applying the same function to two samples does
not identify the samples. A convention that reads measured data retains
the dependency. A fixed parameter used to compute a theoretical reference
can also specify the point at which you test that reference.

In an audit, inspect each observation's `lineage`. The `definitions` field
names fixed quantities used to construct empirical values.
`prediction_inputs` lists fixed inputs used only through theoretical
references. Each `selections` entry records a predicate and its inputs,
including the table columns used to select rows. The receipt also identifies
conventions, fits and the tables or columns read to compute the values.
Independent literals with equal values have different
origins. If you copy a reported number by hand, Plumb cannot recover its
source. Import the original declaration instead.

### Account for overlap between observations

A joint comparison cannot count the same data twice. Copying a data file
under a new name preserves its identity. A ladder summary and an anchor
it uses also share inputs. Two marginals from one fit, such as
`planck_2018_h0` and `planck_2018_rd`, cannot be treated as independent.
The finding `blocked unknown_dataset_dependence` flags dependence the
comparison has not accounted for.

## Find conflicts that appear only in joint checks

Use `consistency_graph` to test whether one point in the parameter box can
meet the joint budget. A passing result records a witness in
`witness.<parameter>` and certified bounds on the joint minimum in
`measures["chi2_min"]`. For independent partitions, `measures["q_dmap"]`
bounds the difference between the joint minimum and the sum of the separate
minima. Both objects have exact rational `lo` and `hi` endpoints.

If the lower bound exceeds the budget throughout the box, Plumb reports
`conflict certified_enclosure` and looks for minimal conflict cores. A core
is a group of observations whose conflict disappears when any member is
removed. In the receipt, `conflict_core` names a conflicting group.
`conflict_core.minimal = "proved"` certifies its minimality.
`conflict_cores` lists up to 20 certified minimal cores.
`conflict_cores.complete` tells you whether that list is exhaustive.
Fixed parameter bindings in a conflict appear as `<check>::fixed.<parameter>`
in the assumptions.

`assumption_hitting_sets` lists up to 32 sets, smallest first. Each set
touches every detected minimal core, and removing any assumption from the
set leaves a core untouched. Its `complete` flag describes the search for
these sets across the detected cores. If a detected core has no assumptions,
`sets` is empty and `complete` is true. Relaxing a set still requires a new
consistency check.

In this example, `obs_x`, `obs_y` and `obs_sum` require incompatible
values of $x + y$. Plumb reports `conflict_core = "obs_x,obs_y,obs_sum"`.

<!-- plumb:check -->
```plumb
assumption stat.g: statistical

role demo.x: Dimensionless
role demo.y: Dimensionless
role demo.s: Dimensionless
role demo.b: Dimensionless

measurement obs_x: demo.x {
  value 5
  noise gaussian(sigma = 1) assuming stat.g
}

measurement obs_y: demo.y {
  value 5
  noise gaussian(sigma = 1) assuming stat.g
}

measurement obs_sum: demo.s {
  value 0
  noise gaussian(sigma = 1) assuming stat.g
}

measurement obs_bystander: demo.b {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
}

theory linear_net {
  param x: Dimensionless
  param y: Dimensionless
  param b: Dimensionless
  predict demo.x = x
  predict demo.y = y
  predict demo.s = x + y
  predict demo.b = b
}

compare indirect_tension: obs_x, obs_y, obs_sum, obs_bystander ~ linear_net
  at x in [-10, 10], y in [-10, 10], b in [-10, 10]
  accept chi2 <= 9
  expect conflict certified_enclosure
  by consistency_graph
```

A linear fit can add an upstream estimate with `pin p from upstream.p`.
Use `pin (a, b) from upstream.view` for coordinates with joint covariance.
Declare each upstream fit in one pin. Plumb checks parameter roles, the full
data identity, nuisance pooling, and conditioning before using these rows.

Use `valid p in [-1 mag, 5 mag]` on a linear fit to declare a closed validity
range for design coordinate `p`. A pin checks any declared downstream range
and the fitted coordinate against the upstream range, after unit conversion.
A declared downstream range must fit entirely within the upstream range.
A comparison checks its prediction over the whole point or parameter box it
uses. Plumb blocks evaluations wholly outside the range and returns
`unresolved` when an enclosure crosses its boundary. A projected view needs
an axis giving each restricted design coordinate up to an affine change of
units to retain a certificate. A fit consuming a restricted factor uses
`pin` to identify the corresponding design coordinates.

An exact affine GLS likelihood has zero Gaussianity defect. If the emitted
likelihood approximates a richer model, `defect <= 1/4` declares a uniform
absolute error of at most 1/4 in its chi-square contribution over the validity
domain and over the nuisance values used in the likelihood. Use the same
additive reference as the emitted likelihood. Supply
this bound from a justified model discrepancy or remainder estimate. Plumb
records the declaration as a premise. It adds the fit's own bound to any
upstream bounds and widens the chi-square enclosure in both directions.
An upper budget passes only when the widened upper endpoint is within budget.
A conflict requires the widened lower endpoint to exceed it.

A fit factor's `mean` and `cov_stat` describe the estimate with the named
systematic shifts fixed at zero. Signed loadings and bounded responses describe
how the estimate moves with those shifts. When the residuals constrain a
nuisance, comparing this conditional summary alone can give a different
center, variance and verdict from a Gaussian-marginalized fit of the original
data. Its center and variance can depend on how a published covariance was
split into statistical noise and named loadings. Plumb withholds the
Gaussianity defect certificate when the factor drops residual dependence.
Use the original observations to evaluate the full likelihood. The consumer
reports the upstream fit's chi-square separately.

## Check whether a conflict reuses fit data

A standalone study maps receipt identities to dataset families, including
partial sample overlap. Save this example as `study.plumb`.

<!-- plumb:check -->
```plumb
study detector {
  datasets ["calibration", "beam"]
  source paper pin "Run 17 archive, release 2025-02-13, Table 4"
  fit published from paper uses ["calibration"]
  identity lab.anchor = ["calibration"]
  identity benchmark.beam_run = ["beam"]
  identity lab.catalogue = []
  reviewed lab.reading
}
```

```sh
plumb lineage study.plumb --json
plumb lineage study.plumb --receipt trial/receipt.json \
  --control baseline/receipt.json --fit published --json
```

Use the canonical observation symbol after `reviewed`. Map its data sources
with `identity`, including origins, empirical definitions, lineage tags,
fits, inline tables, releases and object catalogues. For example, if
`lab.anchor` supplies the measured value, its mapping above identifies
the calibration family even when the observation has a different name.
Write a receipt fit `lab::reduction` as `lab.reduction` in the study.
An empty list recognizes a key without assigning a family. An outside
result requires a reviewed observation, all named sources recognized
and at least one family for **each** core member. Review raw data files
and literal values as part of the observation that uses them.

Plumb checks for shared data even when a family mapping is missing.
It matches an external table by content digest and an inline table by
its defining symbol. Two selections share an input if they intersect
in a table column, release row or catalogue object. An entire source
includes all its selections. Different columns alone give no evidence
of reuse. A shared family can still identify overlap between reductions.
Equal numbers, common conventions, prediction inputs and selection rules
alone do not establish shared measurements.

Use a control with the same standard library lock. Different scopes can
share standard observations. To compare local names across scopes, run
both audits against the same locked workspace. Two unlocked receipts can
share local names only when their input digests match. A local name in
another workspace cannot establish overlap or disjointness.

A core contained in one control core is a `control_tension`. Other shared
inputs or families give `shares_control_data`. An outside result needs a
fully covered control with at least one conflict core. Every control
conflict must be localized and every core resolved and reviewed. A single
observation can localize its own block. A truncated search retains known
overlaps and leaves other control relations `unknown`. Without a control
the relation is `unknown`.

For a named audit, `lineage` reads the published fit directly
from the experiment in the receipt. An explicit `--fit` must agree with
that declaration. For an unnamed audit, omit `--fit` for an unpublished point.

Only a core outside both gets `unrelated_to_fit_and_control: true`.
This describes the reviewed input inventory and the control's conflict
cores. It cannot establish statistical independence. An undecided result
is `null`. Plumb records the citation without fetching it. These annotations
grant no premises, never change the audit verdict and never attribute a
joint conflict to each member.
