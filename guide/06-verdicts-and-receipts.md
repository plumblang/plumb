# 6. Verdicts, Receipts & CLI Reference

Plumb reports a verdict for each check and an overall result for an audit.

## Read a check's verdict

Use `expect ...` in a `claim` or `compare` to record its intended result.
`plumb validate` verifies those expectations.

| Verdict | `expect` syntax | Meaning |
| --- | --- | --- |
| `Compared` | `expect compared` | Empirical comparison succeeded and stayed within the acceptance budget. |
| `ConditionalResult` | `expect conditional_result` | Theoretical or mathematical `claim` certified under its declared assumptions. |
| `Conflict` | `expect conflict exact_witness`<br>`expect conflict certified_enclosure`<br>`expect conflict declared_budget_exceeded` | Certified conflict (exact point witness, certified enclosure across the full domain/box, or declared budget exceeded at the fixed point). |
| `NonIdentifiable` | `expect non_identifiable` | The fit found a dependent parameter direction or an unbounded systematic has a nonzero response. |
| `SystematicsLimited` | `expect systematics_limited [from <id>, ...]` | Allowed deterministic shifts change whether the budget is met. Inspect the finding’s `evidence`. |
| `Unresolved` | `expect unresolved bound_too_loose`<br>`expect unresolved work_limit`<br>`expect unresolved optimizer_inconclusive` | Checker could not certify pass or conflict within its precision or work limits. |
| `Blocked` | `expect blocked <reason> [from <id>]` | Scientific prerequisite failed (see refusal reasons below). |
| `OutOfScope` | `expect out_of_scope out_of_claimed_scope`<br>`expect out_of_scope regime_not_applicable` | Reserved for explicit scope exclusions. Current checks do not emit this disposition. |
| `Unassessed` | `expect unassessed open_obligation`<br>`expect unassessed no_applicable_checker` | Declared `open` or no applicable checker exists. |

A Lean proof check can also report `unresolved timeout`.

`unresolved work_limit` means the check stopped at a fixed work limit before it
could decide. Examples are the evaluation step budget of a claim or comparison,
expressions nested more than 128 levels deep, the cell or panel limit of a box
search or ODE certificate, the search caps of `consistency_graph`
(`max_bb_nodes`, `max_validated_boxes`, `max_sweeps`, `max_box_dimensions`,
`max_shared_box_nodes`), and more than `max_box_dimensions` (10) bounded
systematics in one `bounded_gaussian` or `gaussian_ldlt` comparison or
`validated_gls` fit. The detail names the limit and how to stay within it,
for example by binding repeated subexpressions with `let`. `unresolved
optimizer_inconclusive` is reserved for genuinely inconclusive non-budget
outcomes (for example, a strict open bound whose optimum lies on the boundary).

### Why a check was blocked

| Reason | When Plumb emits it |
| --- | --- |
| `missing_bridge` | No prediction of the theory (own or inherited) targets an observed role and no chain of at most six rules reaches it, or the named prediction does not target the role. |
| `ambiguous_bridge` | Two predictions of the same theory target an observed role, or two rules both reach it. Name one prediction as the model, or remove the duplicate route. |
| `missing_asset` | A checker needs an asset it could not load, such as a missing Lean sidecar in a live run. Check the referenced path. Missing declared data files are caught before the check. |
| `missing_assumption` | Required statistical/calibration premise is absent. |
| `unsupported` | A `where` clause cannot be expressed as a Lean hypothesis; a `certified_root` residual contains an integral whose limits move with the root variable; an `ode_residual` system or surrogate cannot be differentiated; an `ode_enclosure` read has a time without an enclosure, a negative or non-exact error bound, a disallowed parameter argument, or sits under a binder; or an element unit is declared on a fit design/basis matrix, a `correlated` cross covariance, or a CSV or large FITS covariance whose unit differs from the observation's unit squared. |
| `backend_unavailable` | A Lean obligation was reached on a host without a capable Lean/Lake backend (or with `PLUMB_LEAN_DISABLE=1`). |
| `domain_violation` | Expression undefined on domain (e.g. division by zero, `log` of non-positive), empty quantifier box, a definition's `when` guard is proved false, or a rule's `valid when` premise failed / could not be certified. |
| `incompatible_conditioning` | Observable's `conditioned on ... requires ...` assumption is not granted by the theory or by a prediction or rule the comparison evaluates (an inherited prediction stops granting once the child theory replaces something it reads). |
| `unknown_dataset_dependence` | Two combined observables share a data leaf (the same data column or a shared posterior), share a hidden `includes` covariance nuisance, or multiple alternative models share one observation (`joint(...)`). |
| `unspecified_uncertainty` | A measurement or inference supplies a numerical value to a statistical comparison without a declared uncertainty model. The finding names the source. |
| `axis_mismatch` | Row labels, row order, lengths, physical dimensions, or axis manifest digests do not match. |
| `non_positive_definite_covariance` | The covariance is not positive definite or a standard deviation is zero or negative. |
| `unconsumed_bias` | Outcome truncation (`select truncate observed`), outcome-dependent covariate mask, a bounded systematic under a checker without a box term (such as `gaussian_bound` or `published_null_test`), a rule or sibling prediction arm reading a role whose prediction carries a bounded shift, or a post-selected Bell bound below Larsson's threshold. |
| `blocked_by_upstream` | An upstream check referenced via `scope ... after` or `derived from` did not pass. |
| `circular_calibration` | The model side reads a data leaf that is also measured on the observed side. |

A definition's `when` guard is checked on the inputs to the call. A guard proved
false yields `blocked domain_violation`. A guard that Plumb cannot certify over
the input range yields `unresolved bound_too_loose`, or `unresolved work_limit`
when `consistency_graph` runs out of `max_validated_boxes` splitting the box.
The detail names the guarded definition. In an audit, a blocked comparison contributes to `incomplete`, and
an unresolved comparison contributes to `unresolved`.

## Save and inspect a receipt

Run `plumb check target.plumb --out runs/attempt-1` to save `report.md` and
the machine-readable `receipt.json` (`plumb.receipt/v1`). Ordinary checks
record the digests of the files they actually read. Pass `--force` with
`--out` to replace an existing attempt.

- The `envelope` records the attempt ID, optional `predecessor_attempt_id`, time, Plumb version, target, execution state, and evidence digests. Passing `--parent <receipt.json>` on `plumb check` or `plumb audit` verifies the parent receipt's digests, completed execution state, and matching scope before linking `predecessor_attempt_id` (exiting `2` if tampered, missing, incomplete, or from a different scope). When `--parent` is passed with `--json` (even without `--out`), stdout emits the full `Receipt` JSON so the attempt chain stays intact.
- The `body` records coverage counts, findings, expectation checks, `axiom_summary`, `open_goals` when anything is missing, and (for audits) `audit_summary`. Each finding gives its disposition, assumptions, active biases, checker and relevant measures. Active biases list the observation's stages in declared order, then each bounded shift a theory's prediction carries as `<theory>.shared.<bounded>`. The `bridge_id` field identifies the prediction or rule chain when applicable.
- In an audit, `coverage.incomplete` counts individually blocked and unassessed obligations. `coverage.joint_excluded` lists evaluated Gaussian blocks skipped by `global_joint` because they share data with included blocks, or because shared nuisances are already absorbed into the reported covariances and the cross-covariance is unknown. Published endpoint blocks (`by exclusion_contour`) are evaluated individually and recorded in `global_joint.measures["joint.endpoints"]` rather than `coverage.joint_excluded`. The field is omitted when the list is empty. The terminal summary and `report.md` show the count and IDs when any blocks were skipped.

For [external reductions](03-language.md#record-an-external-reduction),
`body.artifact_provenance` maps each verified output file's SHA-256 to a
`script` and an `inputs` array. Each entry gives `path`, `sha256` and
`supplied`. A value of `true` means Plumb checked that file's bytes. A value
of `false` records a declared digest. Multiple names or FITS extensions of
the same file share one history. Conflicting histories fail the check.
Changing a pin changes the replay identity even when the result is unchanged.
The field is omitted for runs without these declarations.

### Reading audit scores in the terminal

Short terminating scores appear with their exact fraction. For example,
`6.25 (25/4)` is one value. A line such as `Core chi2 >= 6.25 (25/4)`
gives a lower bound for the conflicting observations. Use `Full check`
for the minimum over the whole check when Plumb can report it. An equals
sign marks an exact value. Keep the inequality or interval when the
output gives only a bound. At a shared witness, compare each block's
score with the limit for that block.

### Reading numerical results in JSON

Receipts and JSON reports use strings for exact scalars such as `"0"` or
`"-1/3"`. A closed interval is one object with two ordered endpoints, for
example `{"lo":"-1/3","hi":"5/7"}`. Each endpoint is an integer or a reduced
fraction with a positive denominator. Equal endpoints are allowed. The same
convention applies to numerical measures, comparison records (`record.value`),
and the `left_value` and `right_value` of a comparable pair. Check the
metric before doing arithmetic. The categorical metric
`published_contour_membership` reports `"entire admitted box"` when all
the published contours admit the box.

Read the named quantity directly. For example, Python can keep a two-sided
score exact throughout a budget check.

```python
from fractions import Fraction

score = finding["measures"]["chi2"]
if isinstance(score, dict):
    lo, hi = Fraction(score["lo"]), Fraction(score["hi"])
else:
    lo = hi = Fraction(score)
```

A finding can certify just one side. The literal key `measures["chi2.hi"]`
gives an upper bound at a witness. If only a lower bound on a minimum is
certified, its key is `chi2_min.lo`. A lower bound on the nominal score
(`chi2_no_sys.lo`) and an upper bound after shifts (`chi2_with_sys.hi`)
describe different calculations. Keep them separate. A blocked finding
may have no score. Use the disposition for the verdict and treat explanatory
text such as `detail` and `witness` as prose.

On a conflict, `core.chi2_min.lo` bounds the minimum χ² from below for
the observations in `conflict_core`. That group can be a subset of the
check. For the full check, use `chi2_min` (an enclosure) or `chi2_min.lo`
(a lower bound) when recorded.

## What a result rests on (`plumb axioms`)

`plumb axioms target.plumb` lists every assumption the module's checks reach,
including those inherited through imports, predictions and rules. It sorts
each assumption into exactly one of five groups:

| Group | Contains | How it changes |
| --- | --- | --- |
| **Discharged** | Premises proved by a passing claim. Shows the claim, its checker, and for Lean the theorem and the axioms it uses. | Grows as you prove more. |
| **Postulates** | Unproved `ontology` premises that define the theory. | Can only be tested against data, never proved away. |
| **Empirical floor** | Unproved `calibration` and `statistical` premises behind the measurements. | Changes only with deeper raw observations or new systematics. |
| **Open premises** | Unproved `regime`, `numerical` and `mathematical` premises. | Shrinks as you replace approximations with proved results. |
| **Tested domain** | The parameter ranges a verdict is quantified over: each `compare ... at <param> in [lo, hi]` box and each theory parameter box a search uses when `at` leaves the parameter unbound (ids `<compare>::box.<param>`), each exact `at <param> = <value>` point of a conflict (`<compare>::fixed.<param>`), and each theory `where` constraint (`<theory>::where.<n>`). | Widen or narrow them by changing the box, point or constraint. They are not proof obligations. |

Add `--theory <name>` or `--scope <name>` to inspect an audit, with the same
defaults as `plumb audit`. Add `--obligation <name>` to keep only what one claim,
comparison or scope check reaches. `--json` prints the five groups as sorted
arrays with their `counts`. A name that was not checked, or a module that does
not compile, exits with code `2`.

Every receipt records the five counts in `body.axiom_summary.counts` and the
ids of the open premises in `body.axiom_summary.open_premise_ids`. `check --json`,
`audit --json` and `plumb serve` carry the same `axiom_summary` at the top level, and `report.md` lists the counts and open premise ids under **Assumptions**. Track the
number of open premises across attempts to see a study's assumptions being
proved; a contradiction over a wider tested domain is a stronger result, not a
larger debt.

## Auditing a candidate theory

```sh
plumb audit candidate.plumb --scope std.cosmology.expansion
```

Plumb selects the theory when the candidate file declares only one. Use
`--theory <name>` to choose among several. A workspace referee scope must
match its lockfile, including its dependencies. Embedded `std.*` scopes are
already pinned.

An audit tests the candidate's predictions over its declared parameter
ranges against a scope's observations and budgets. Use `accept chi2 <= alpha`
to derive a block's χ² cutoff from the scope's significance level and the
number of selected Gaussian rows. A numeric cut sets a fixed budget.
See [Scopes and audit policies](03-language.md#scopes-and-audit-policies).
To use a conditioned observation, the comparison must establish its
required premises. These can come from the trusted theory, an explicitly
allowed candidate premise, a verified library claim, or a prediction or rule
evaluated for those rows. Candidate assumptions use `*.cand.*` and appear in
the receipt.

Declare `audit my_theory against std.cosmology.expansion` in the file to run
the same audit with `plumb check`.

The `observed` array lists the observations each block tested. Match its
`name` to the conflict-core entry and use `lineage` to inspect upstream
observations, source tags, releases and objects. A `null` selection names
the entire release or catalogue.

### Reading an audit

Start with `body.audit_summary` in a receipt. A plain `plumb audit --json`
report puts `audit_summary` at the top level, as does `plumb check --json`
for an inline audit. With `--out` or `--parent`, the JSON is a full receipt.
These fields describe a search audit. Explicit external backend points and
`plumb parity` have their own results.

When a χ² score is too long for the terminal, `plumb audit` and `plumb show`
print decimal bounds marked `outward`. A conflict core uses a lower bound
(`Core chi2 >= ...`), a passing `chi2.hi` score uses an upper inequality, and
an exact scalar or full minimum uses an enclosing interval. These bounds are
rounded with exact integer arithmetic. A displayed endpoint need not equal
the score. Use `--json` for exact rational values, or read the saved receipt.
Short scores retain their exact display.

During a native `plumb audit`, **Declared limit** shows a block's scope
rule. Compare the whole block's score with that rule. A blocked block has
no decision against its limit. When the evidence changes under a
replacement rule, **Replacement history** traces the route and any
replacement limits. A calibrated rule reports its significance level.
Read `next` as a suggested follow-up. A conflict or a refusal can be the
answer to the question you asked. Keep the submitted model and receipt.

`plumb show` reads only a receipt. To inspect the original scope limits,
run `plumb requirements` with the candidate and scope from the same
workspace. The receipt alone does not include the source declarations.

| Field in `audit_summary` | Question it answers |
| --- | --- |
| `empirical` | Did the candidate satisfy the observations and budgets in the tested domain? |
| `coverage` | Did every required check receive an evaluation, including linked scopes and joint checks? |
| `tested_domain` | Which coordinates were fixed, profiled or checked over a whole box? Where is the verified witness? |
| `conflicts` | Which required obligations conflict, including mathematical claims? |
| `uncertainty` | Which checks depend on systematics or remain undecided? |
| `unused_parameters` and `non_identifiable` | Which added parameters lack effective readers? Which checks found a degeneracy? |
| `predictive_surplus` | Could the added freedom be serving only to accommodate a baseline conflict? |
| `complexity` and `study_admission` | What does the theory cost under the declared counting rules, and does it meet the study limits? |

All results are conditional on the recorded premises. Review
`body.axiom_summary.counts.open_premises` and
`body.axiom_summary.open_premise_ids` even when the candidate agrees.
An open premise can be part of a completed conditional test.
`unsatisfied_conditioning` lists all identified missing premises that
block a comparison. Check the observation-specific goals for details.
A checker that requires an interval cannot use a Gaussian covariance
in its place. In that case the next action is `resolve_blocker`. Granting
an additional premise would leave the input mismatch unresolved.

**Read agreement and coverage together.** `empirical: agreement` requires a
completed scope, at least one empirical comparison, and all required checks
to clear their budgets and prerequisites. This includes the common assignment
required by the joint checks and any declared `q_dmap` cut. A certified
statistical conflict yields `empirical: conflict` even if other evidence is
missing. Otherwise the result is `undetermined`. A failed mathematical claim can
contradict the audit without establishing an empirical conflict.

`coverage: incomplete` includes blocked, unassessed or excluded obligations,
an empty scope, and blocks excluded from the joint check. A partial joint fit
cannot establish agreement. Inspect `body.coverage.joint_excluded` even when
`body.coverage.incomplete` is zero. An evaluated but inconclusive search
can have `coverage: complete` and `empirical: undetermined`.

For example, a fixed point can violate the local distance budget while a
second block lacks a prediction. The result retains `empirical: conflict`,
`coverage: incomplete` and the conflicting block ID. The conflict applies
only to that point under the stated premises. The rest of the theory's
parameter box remains untested.

### Scientific status and next action

`status` gives the first applicable scientific status. Additional statuses
appear in `secondary_statuses`. Check both when filtering.

| Status | Meaning |
| --- | --- |
| `contradicted` | A required test establishes a conflict. |
| `incomplete` | Required evidence or joint coverage is missing. |
| `unaffected` | A check found a non-identifiable direction, or a comparison leaves added parameters unused. |
| `unresolved` | A required search or claim remains undecided, there is no empirical comparison, or a baseline refit leaves accommodation undecided. |
| `systematics_limited` | The conclusion depends on allowed systematic shifts. |
| `accommodation` | At least one added parameter affects only observations in certified baseline conflict cores. |
| `consistent` | The candidate agrees conditionally and none of the other statuses applies. |

Candidate findings take precedence in table order. A baseline refit runs only
after empirical agreement and can add `accommodation` or `unresolved` even
when `unaffected` or `systematics_limited` applies. If one parameter
accommodates a conflict while another is inconclusive, both statuses appear,
with `accommodation` first.

`next_action` suggests a step for the primary status. For a conflict,
`review_point`, `review_slice` or `review_conflict` identifies the extent of
the result. For gaps, follow the finding and its open goals. A missing
prediction calls for `provide_bridge`, absent data for `supply_data`,
overlap for `resolve_overlap`, and failed conditioning for
`check_conditioning`. A search may benefit from `supply_witness` or
`refine_bounds`. `review_baseline` concerns the refit of the reference theory.
`review_assumptions` asks you to check the scope and premises before
interpreting agreement.

`uncertainty.systematics_limited` maps each affected obligation to
`limited_by` and `evidence`. A `feasible_witness` satisfies the cuts using
allowed bounded shifts. A `cutoff_crossing` shows sensitivity to those shifts
without certifying a common assignment. Only the former can support empirical
agreement. `uncertainty.unresolved` maps each undecided obligation to its
reason. The original findings retain the enclosures and numerical details.

`unused_parameters` lists newly added free parameters that cancel out or have
no effective reader in the planned checks. A parameter absent here can still
count as measured by another loaded referee scope. `non_identifiable` maps
obligation IDs to a certified direction, also recorded in the finding's
`disposition.outcome.direction`. `dependent_parameters` names the coordinates
that vary along any certified null direction of a fit.
`unbounded_systematics` names the active unbounded shifts. Empty lists provide no general proof of identifiability.

A parameter can occur in an equation without giving a prediction any
freedom. For example, `param x in [0,8] where (x - 6)^2 == 0` admits only
`x = 6`. The predictions `x - 6` and `x` are both constant on that domain.
A search starting at `x = 6` without the constraint still has the full
interval to explore. Check `tested_domain.constraints` and `profiled` to
distinguish the two cases. If the checker cannot establish how a parameter
affects a prediction, the surplus assessment can remain inconclusive.

A required control can also restrict the domain. Suppose two theories
inherit the same `param y` and the control requires `where y == 0` or `at y = 0`. Then
`x*y` is zero throughout the shared domain, so that prediction cannot
distinguish values of `x`. An independently declared `y` in the control has
no such effect. A best fit at `y = 0` alone leaves other allowed values
available when Plumb tests sensitivity.

### What the baseline can establish

After empirical agreement, Plumb checks which observations read each
parameter added relative to each distinct `baseline`. When there are active
readers, Plumb refits that baseline against the observations and cuts the
candidate faced after routing, including companion scopes and their joint
requirements. Reader analysis can retain a dependency when cancellation
cannot be certified. Establishing independent predictive power requires
additional evidence.

| `predictive_surplus.status` | Interpretation |
| --- | --- |
| `not_assessed` | The candidate lacks certified empirical agreement. |
| `no_baseline` | No active scope declares a reference theory. |
| `no_added_parameters` | The candidate adds no free parameter relative to the reference. |
| `no_active_readers` | The active observations read none of the added parameters. |
| `no_baseline_conflict` | The refit found no baseline conflict to accommodate. |
| `outside_core` | Each read parameter has a reader outside the known and possible conflict cores. |
| `inconclusive` | Missing or inconclusive evidence leaves core membership or parameter use undecided. |
| `accommodation` | At least one added parameter has readers confined to certified cores. |

For multiple baselines the last applicable row summarizes the results.
Inspect `predictive_surplus.baselines[theory]` for each reference's `status`,
`readers` by added parameter, `conflict_core`, `possible_core` and
`unverified_observations`. An observation in `possible_core` lacks a
certificate of membership. `accommodated_parameters` and
`inconclusive_parameters` can both be nonempty. The optional
`audit_summary.accommodation` collects confirmed `parameters`,
`conflict_core` and `relabeled_assumptions` across baselines.
A missing baseline prediction can leave a refit inconclusive even when
the candidate's own comparison is complete and agrees.

### Study admission

`study_admission.status` is `not_applicable` when no study limits were
declared, `within_limits` when all were met, or `rejected` when any was
exceeded. Each entry in `study_admission.limits` records `scope`, `metric`
(`price` or `free_parameters`), `maximum` and `actual`. Equality meets a
limit. Linked scopes use their own baselines and limits. Admission neither
certifies a scientific result nor overrides a conflict, missing evidence or
an inconclusive refit.

`complexity` records the primary scope's counts. The reported `price`
adds `free_parameters`, `numeric_literals` and `dropped_assumptions`.
`candidate_assumptions` is a separate count. Added non-degenerate boxes
and widened baseline boxes contribute to the parameter count. A fixed box
contributes its fixed value once. Constant expressions count as their
simplified value, with structural values $0$, $\pm1$, $\pm2$ and $\pm1/2$
excluded when dimensionless, and zero excluded in any unit. The $\pi$
inside an angle unit adds no literal, so `37 deg` costs the same one
literal as `37`.

Numbers inside standard-library or referee definitions and tables are
excluded from the candidate's literal count. For example, `3 * x` may
cost one literal more than calling a trusted helper that computes the
same expression. Both can give χ² = 0 and the same scientific result
while only one meets a study's price limit.

### Inspect requirements and explain a finding

Start with `plumb requirements --scope std.gravity.cassini`. The referee
asks for a dimensionless `gravity.ppn_gamma_minus_one` prediction. The
`cassini_gamma` inference requires `regime.ppn_metric` and assumes
`stat.ppn_marginal`. A scope's `allow` list gives permission to use a
premise. It does not establish that premise.

With just `--scope`, Plumb resolves the standard library or a pinned local
referee in your workspace. It lists linked scopes, obligations, prerequisites,
observations, roles, units, axes and cuts. No candidate has run, so `status`,
`coverage`, `axioms` and each `disposition` are null in JSON.

For a direct scalar scope, run `plumb requirements --scope weighing --template`
to print a starter candidate to stdout. Save it as a new `.plumb` file and
replace every `?` expression hole with your model's prediction. The template
imports the scope's module and lists each distinct required role, its unit,
and the relevant scope cuts. Add parameters, assumptions and imports when
your model calls for them. An unfilled hole is rejected by `plumb audit`.
Templates refuse scopes whose requirements
depend on coordinates, conditioning, routing, or other check kinds. Use the
ordinary `requirements` report to inspect those cases. The template reads
existing pinned data without fetching or writing cache files.

After filling `candidate.plumb`, use the audit command in the template.
Plumb picks another theory name if `proposal` is taken.

Try the [named experiment](03-language.md#run-a-named-experiment) in
`test.plumb`. Use `--case` for its fixed coordinates or select a theory and
scope explicitly for a separate search.

```sh
plumb requirements test.plumb --case null --json
plumb requirements test.plumb --theory light_time --scope std.gravity.cassini
plumb why test.plumb --case null --obligation std.gravity.cassini::cassini
plumb audit test.plumb --case null --out runs/null
plumb show runs/null/receipt.json
plumb why runs/null/receipt.json --obligation std.gravity.cassini::cassini --json
```

In `requirements` JSON, use the keys of `obligations` as exact IDs. Compare
`declared` with `observed` to see which observations the checker recorded
after routing. A blocked check can have no recorded observations.
`required_roles` lists prediction targets. Look them up under
`observations[observation].roles` and inspect `bridge_id`, `open_goals`
and `axioms` to see how far the candidate gets.

`why` reads a saved receipt directly, verifies its integrity and needs no
source files. Give it a `.plumb` file for a live run. The JSON includes
the exact `finding`, its `provenance`, the audit's `coverage` and a
`next_check`. A blocked finding marks a gap in coverage even if an upstream
comparison found a conflict. Follow `upstream` from the immediate blocker
to its cause. `missing_upstream` names a prerequisite whose finding the
receipt did not retain. Neither command changes assumptions or source files.
Use `plumb explain P0312` for a diagnostic code. To inspect a saved run,
give `show` or `why` the `receipt.json` inside the run directory.

### Open goals

An `incomplete` result says that something is missing. The receipt's
`body.open_goals` says what. Each goal names one gap, the block it blocks and
the step that closes it, so a physicist or an agent can act on it without
reading the findings:

| Kind | Meaning | Typical next step |
| --- | --- | --- |
| `missing_prediction` | The theory supplies no prediction for an observed role. The goal names the `role`, its `expected_unit`, the observation's `coordinate_axes` and the `theory`. | `add_prediction`: add `predict <role> = ...` to the theory. |
| `broken_premise` | A conditioned observation requires premises the model does not grant. `missing_premises` lists every one, including premises an extending theory withdrew. | `grant_premises`: grant the premises through a reviewed prediction or rule. `promote_observation`: test against the deeper observations named in `promotion_targets` instead (through their `supersedes` routes), together when a replacement budget runs them together. When the dropped premises are also required at the next tier, `promotion_targets` names the deepest tier the `supersedes` routes reach and the summary lists the promotion chain. When the scope refused that route, or two tiers compete for the next step, the summary says why and each competing observation gets its own path. |
| `missing_response` | The referee named an unknown connection between physical roles with a [typed open question](03-language.md#scopes-and-audit-policies). | `define_response` lists the inputs, output, required premises and `response_kind` (`physical` or `measurement`). |
| `missing_data` | The gap is empirical: an `open` phenomenon, combined observations whose shared data is unknown, a comparison whose data artifact is unpinned or absent, or a value without an uncertainty model. | `supply_empirical_input`, with the `reason` (`open_obligation`, `unknown_dataset_dependence`, `missing_asset` or `unspecified_uncertainty`). |
| `unproved_assumption` | One goal per open premise that `plumb axioms` reports: an undischarged `mathematical`, `regime` or `numerical` premise. | `discharge_assumption` with the checkers that could prove it, for a declared `mathematical` or `numerical` premise that a claim in your module may discharge; `needs_statement` is `true` when the premise has no `states <proposition>` yet, which it needs first. It closes when a passing claim discharges it. Other goals have no next step: standard library premises are discharged only inside the standard library, an audit candidate cannot discharge referee premises, and a `regime` premise closes only when you restate it as a proved premise or derive it. |

Missing data is never reported as a missing prediction: the first three kinds
separate gaps in the published data from gaps in the candidate theory.
`unproved_assumption` goals are a to-do list and never change a check's
disposition or the audit status, so a `consistent` audit stays `consistent`.

A goal on a blocked check is attributed to the check that caused it, so a
check blocked only by an upstream check adds no goal of its own. Blocks
refused for other reasons, such as an axis mismatch or a non-positive-definite
covariance, keep their disposition and add no goal. An `incomplete` audit can
therefore have fewer goals than blocked checks.

Each goal has a stable `id` of the form `goal:<block>:<kind>:<target>`, where
the block is the blocked check, or `module` for an `unproved_assumption` goal,
and the target is the role, observation, check or assumption. Goals are sorted by kind, block,
observation and `id`. `report.md` shows them in an **Open Goals** table under
the audit summary, where an `unproved_assumption` goal shows the premise's
kind. `plumb check` and `plumb audit` print the goal counts and the first three
goals that block a verdict or have a next step; run `plumb goals` for the rest.

Run `plumb goals` to get only the work list:

```sh
plumb goals candidate.plumb --scope std.cosmology.expansion
plumb goals candidate.plumb --scope std.cosmology.expansion --json
```

Without `--theory` or `--scope`, `plumb goals` checks the file as `plumb check`
does, including an `audit ... against ...` declaration in it. With `--json` it
prints `{"status": ..., "open_goals": [...]}`, where `status` is the audit
status, or `null` when the file runs no audit. Close goals one at a time and
rerun: a closed `missing_prediction` or `broken_premise` can expose a
certified conflict that was hidden behind the gap.

`scope_notes` records the text and optional name of each `note` grouped by scope. These entries are included in `report.md`. Use `open` when a phenomenon should count as an unassessed obligation.

Plumb evaluates `accept q_dmap <= T` in search mode. A declared `q_dmap` cut has its own finding. Its measures give the threshold, the certified bounds when available, and the result. The cut passes when the upper bound is at or below the threshold. It contradicts the audit when the lower bound is above the threshold.

The likelihood blocks must form a complete independent partition. A missing
block or a failed prerequisite of one of those blocks leaves the cut
unresolved. An independent control or a published interval can prevent
agreement without changing the certified minima. A published interval
remains a separate obligation even when its prediction depends on the
same parameter as a likelihood block. Its result and any missing premises
remain visible alongside the cut. For instance, two
independent readings of 0 and 6 with unit errors give a minimum joint χ²
of 18 at a common value of 3. Their separate minima are zero, so a
`q_dmap` cut of 10 fails even if another question remains open.

A required check that uses a likelihood block’s measured value to calibrate
its prediction breaks independence. So does a likelihood prediction calibrated
on that check’s observation. Plumb withholds the affected partition’s score in
both cases, including across scopes that share a witness. An unrelated
partition can still establish a conflict.

If the audited scope links other scopes through `share witness with`, the
receipt includes their findings and a combined `shared_witness` finding.
Its measures identify the linked scopes (`joint.scopes`), Gaussian blocks
(`joint.blocks`) and evaluated published contours (`joint.endpoints`).
A named `consistency_graph` comparison against the selected theory can join
an inline Gaussian check in this search. Each check keeps its own cut.
For example, measurements of 0 and 2, each with a standard deviation of 1
and a cut of χ² ≤ 1, admit exactly one shared prediction of 1. Their
individual best fits of 0 and 2 would give the wrong answer if treated as
a common assignment. A named check with its own prediction bridge or
observation-specific scalar bindings may require a separate check. Plumb
withholds agreement when it cannot certify the coupling.

An observation checked in more than one block enters the joint likelihood
once. Every declared cut still applies. If all observation checks are
published contours that enclose the prediction over the entire admitted
box, the box itself certifies the shared witness. Any unresolved or
uncertified obligation withholds the shared witness.

For a parameter shared by Gaussian checks, closed cuts that meet at a
single value can have a witness. A strict cut that excludes that value
can make the intersection empty. The same offset must also satisfy
every check that uses a shared calibration. Even an unbounded offset
can be ruled out if two checks require disjoint ranges.

For a Gaussian check with affine predictions, Plumb can also tighten
the reported parameter ranges using the joint squared residual and each
applicable budget. For example, suppose a reading is $20\pm1$, a model
predicts $a+z$, the allowed offset satisfies $|z|\le1$ and the cut is
$\chi^2\le1$. Then $|a+z-20|\le1$, so $18\le a\le22$. The two
endpoints need different offsets. In a forecast, use the whole surviving
range unless a stronger constraint is established. Reported boxes can
still include combinations that fail a joint check.

For an affine prediction against a published interval, `param.x` can
enclose all values of `x` that could satisfy the interval. If it ends
at 3 while a Gaussian check requires at least 5, no common assignment
exists. The joint finding records `joint.disjoint_parameter` and
`joint.disjoint_checks`. The two findings give the bounds and units.
Overlapping ranges alone leave the question open. A published interval
contributes no Gaussian likelihood or variance.

### Try a joint fit with a single possible answer

Use an empty directory for this example. Put the reviewed measurements,
reference theory and checks in `referee.plumb`. Each measurement has a
standard deviation of 1. The checks require the same prediction `x` to
come within one standard deviation of each measurement.

<!-- plumb:check -->
```plumb
role first

role second

measurement a: first = 0 +- 1

measurement b: second = 2 +- 1

theory common_value {
  param x in [0, 3]
  predict first = x
  predict second = x
}

compare left: a ~ common_value
  accept chi2 <= 1
  by consistency_graph

scope both {
  check left
  check right: b accept chi2 <= 1
}
```

Save the following import in `test.plumb`.

```plumb
import referee (common_value)
```

Lock the two files, run the audit and inspect the shared assignment.

```sh
plumb lock .
plumb audit test.plumb --theory common_value --scope both --locked --out results
plumb why results/receipt.json --obligation both::global_joint
plumb replay results --target test.plumb
```

The left check admits `0 ≤ x ≤ 1`. The right check admits `1 ≤ x ≤ 3`.
Their intersection is the single point `x = 1`, where both checks have
χ² = 1. The joint χ² is 2. Each cut applies to its own term.

The terminal shows `at witness` upper bounds for `[a]` and `[b]` at
`x = 1`. The rows marked `[evaluated separately]` can use different
assignments. Here each check alone reaches χ² = 0. For the exact bounds,
read `a.chi2.hi` and `b.chi2.hi` in the measures of the finding named by
`audit_summary.tested_domain.witness_obligation`. Use `--json` for long
values and the full list of observation groups.

Now change the right cut to `chi2 < 1`. The old lock detects the edit.
After reviewing the change, run `plumb lock .` again and repeat the audit
with `--out strict`. Each check can still pass separately. Their only
common point has been excluded, so the joint finding reports a conflict.

### Tier routing with `supersedes`

A candidate that drops an observation's conditioning premise is never excused from that observation. If the referee library declares a deeper-tier observation that supersedes it, the scope block faces that observation instead:

<!-- plumb:check -->
```plumb
assumption ontology.lcdm_early : ontology
role cosmo.rd : Dimensionless
role cosmo.theta : Dimensionless

inference rd_planck : cosmo.rd = 147 +- 1 {
  conditioned on lcdm_fit requires ontology.lcdm_early
}

measurement cmb_early : cosmo.theta = 1.0411 +- 0.0003 {
  supersedes rd_planck when not ontology.lcdm_early
}

scope early {
  check ruler: rd_planck accept chi2 <= 4
    when cmb_early accept chi2 < 9
}
```

When a candidate that does not grant `ontology.lcdm_early` reaches a block checking `rd_planck`, the block is evaluated against `cmb_early`. The candidate then needs a prediction for `cosmo.theta`, and it can pass or conflict there. The finding records the substitution in its `supersession` measure, for example `rd_planck -> cmb_early when not ontology.lcdm_early`, and the global joint uses the substituted observations. Only observations in the modules the scope's own module imports, directly or transitively, can supersede. A candidate cannot declare observations (`P0342`), so it cannot choose its own deeper tier. When no observation supersedes the summary, the block stays `blocked incompatible_conditioning`, and coverage is `incomplete`. Review the requirement in `unsatisfied_conditioning` before changing the conditioning or supplying deeper evidence.

In the example, a candidate that retains the premise faces the inclusive cut of 4 on the summary. A routed candidate faces the strict cut of 9 on the deeper observation, both in the block and at the shared witness in `global_joint`. The receipt records the applied `when` clause in `supersession`. These numbers illustrate the syntax. The referee must justify each cut for its observable and covariance.

A `when a, b accept chi2 <= 9` clause names the **complete routed block**, including observations retained from the original block. It replaces the joint cut and keeps any cuts that name retained observations, such as `b.chi2 <= 1`. Write a nonnegative, dimensionless number with `<` or `<=`. If the route takes several steps, provide a complete matching budget at every step when the block declares replacement budgets. A missing, partial, or competing budget leaves the audit `incomplete`.

A scalar-to-scalar route can carry the original joint cut when the scope declares no replacement budgets. Box search, `--witness`, and `--fix` apply this rule to blocks of distinct scalar roles too. A block whose sole acceptance cut is a calibrated `chi2 <= alpha` automatically adjusts its degrees of freedom after routing, including for multi-row vectors and repeated scalar roles. If the block has an explicit numeric cut such as `chi2 <= 6`, or adds another cut such as `b.chi2 <= 1` alongside `chi2 <= alpha`, supply a replacement budget when routing changes the degrees of freedom or the routed observations share a role. In these blocks, supply a budget for routes involving vectors as well. A replacement budget is also required, even for a block whose sole cut is a calibrated `chi2 <= alpha`, when one summary has more than one superseding observation for the same dropped premise, when two routes converge on the same observation, or when different dropped premises point to different replacements for the same summary. A named cut on an observation being replaced requires an explicit replacement budget even for a scalar-to-scalar route. Plumb refuses unrecognized acceptance cuts when applying a replacement budget. A route in a scope that declares a `backend` also needs a complete replacement budget if it involves multiple observations. The predictive surplus check refits the baseline against the same observations and cuts the candidate faced after routing.

The `global_joint` finding tests the covered Gaussian blocks at one shared parameter assignment and retains each block's cuts. Its `joint.blocks` measure identifies the included blocks. Its `joint.endpoints` measure lists evaluated `by exclusion_contour` endpoint blocks (recorded on a `conditional_result` `global_joint` finding in search mode when fewer than two Gaussian blocks are evaluated). The `joint.excluded` measure explains each exclusion listed in `coverage.joint_excluded`. Exclusions contribute `incomplete` to the audit verdict, including as a secondary status when the included blocks establish a conflict. If every pair overlaps, the joint finding reports the dependence. A successful check reports the interval in `measures["param.<name>"]` and its declared unit in `measures["param.<name>.unit"]`.

Use `--witness point.json` to propose a starting point such as
`{"H0":"70.02 km/s/Mpc","Omega_m":"0.285"}`. Supply the free coordinates used
by the tested blocks. Plumb can find a different feasible point. Use
`--fix fixed.json` with the same map format to hold coordinates strictly at
their specified values. You can combine the flags for disjoint coordinates.
A fixed coordinate cannot fall back to the original box. Unknown coordinates
or values outside the declared domain are refused with exit code `2`.
Pricing still uses the original theory declaration.

Read `audit_summary.tested_domain` to see what the audit actually tested.

- `theory` identifies the candidate. `kind` is `declared_domain`,
  `fixed_slice` when only some free coordinates were fixed, or `fixed_point`
  when no free coordinates remain. `fixed` records external restrictions,
  `singletons` lists already fixed theory declarations, and `constraints`
  records the theory's `where` predicates.
- `profiled` gives the boxes searched by the evaluated likelihood blocks.
  `whole_box` gives those checked by published contours. A coordinate can
  appear in both. `unprobed` lists remaining free coordinates with no
  evaluated box check. Each search box records its declared Plumb expressions
  under `lo` and `hi`, including any units or names. For the resulting outer
  bounds on feasible values, read the exact endpoints of
  `measures["param.<name>"]` and the unit in `measures["param.<name>.unit"]`.
  Even those bounds can enclose points that fail the cuts.
- `proposed_witness` records the optional input. When a common assignment
  was verified and recorded, `witness_obligation` points to the finding in
  `body.findings`. Read its `measures["witness.<name>"]` and
  `measures["witness.<name>.unit"]` for coordinate values. With only published
  contours, an entire box may be certified without selecting a point.
  A candidate and a control may record parts of a feasible assignment in
  separate findings. If no single finding records their shared coordinates
  with matching values and units, `witness_obligation` is absent even when
  the checks agree. Partial and conflicting results never advertise a
  verified common point.
- Local coordinates have their own entries. For example, if `probe` searches
  the coordinate `z` of the role `duration`, look for
  `measures["coordinate.duration[z].witness"]` and
  `measures["coordinate.duration[z].witness.unit"]`. A fixed value uses
  `.fixed` and `.fixed.unit`. The corresponding premises are
  `probe::coordinate.box.z` or `probe::coordinate.fixed.z`. Neither entry
  establishes a value for a theory parameter that happens to be called `z`.

A control and a candidate can inherit a parameter from the same theory.
When each has one eligible Gaussian comparison, Plumb can try the control’s
fitted point against the candidate’s original box, constraints and cut.
The separate findings retain their individual fits. In the joint finding,
`measures["joint.control"]` names the control that supplied the verified
point. Matching parameter names in unrelated theories do not link their
coordinates. Shared data and calibration errors still need a joint model.

## External MCMC & Fitter Parity (`plumb parity`)

Before launching an external MCMC sampler (Cobaya, emcee, NumPyro, Stan) or numerical optimizer, export Plumb's exact per-block $\chi^2$ and Gaussian log-likelihood (`-0.5 * chi2`, excluding the normalization constant) at a few fixed parameter points (including an off-optimum point with nonzero shared nuisance response):

```sh
plumb parity candidate.plumb --theory my_theory --scope std.cosmology.expansion --points points.json --json
```

`points.json` accepts either a single JSON parameter map (`{"H0": "70 km/s/Mpc", "Omega_m": "0.3"}`) or an array of maps. Every point must specify all declared parameters of the theory as quoted quantity strings and stay inside each parameter's declared `[lo, hi]` box (missing or out-of-box parameters are refused with exit code `2`). Unlike `plumb audit --witness`, `plumb parity` evaluates **strictly at each fixed point** without searching parameter boxes, so external scripts can confirm zero unit, sign, axis-order, or shared-nuisance drift before running chains. The joint disposition still checks each block's cut at that point, including any cut applied during promotion.

For a two-sided score, `chi2` and `log_likelihood` are interval objects.
Multiplying by $-1/2$ reverses the endpoints, so a score from 1 to 9 gives
`{"lo":"-9/2","hi":"-1/2"}` for `log_likelihood`. A one-sided upper bound
`chi2_hi` instead gives the lower bound `log_likelihood_lo`.

An unbounded offset can leave only a profiled lower bound
(`chi2_profiled_lo`). The calibrated acceptance threshold, when computed,
is the interval `chi2_cutoff`. Bounds before and after systematic shifts
use separate fields `chi2_no_sys_lo` and `chi2_with_sys_hi`. These bounds
alone do not determine a point likelihood.

An exclusion check reports `excess` above a published `limit`, or the
`relative_prediction` against a published `interval`, in `contour_unit`.
Its confidence or interval level stays separate from a Gaussian score.

## Comparing Two Receipts (`plumb compare`)

`plumb compare left/receipt.json right/receipt.json` checks the union of the
check IDs in the two receipts. It exits with code `0` and reports
`COMPARABLE` or `REFUSED` per check. Use `--json` for structured results.

For a comparable pair, both checks must have reached `Compared` with the
same standard library lock, method, metric and score unit. The finding's
`comparison_inputs` identifies the empirical question on both sides.

- `units` lists the observed units in operand order. A dimensionless
  chi-square can describe measurements in metres or kilometres.
- `rows_sha256` covers the roles, coordinates, axis order and selections.
- `data_sha256` covers the measured values and their lineage, including
  inputs that cancel in a difference. A fit view also identifies its
  upstream inputs, affine offset and signed nonzero parameter weights.
  Changing the view can change a downstream comparison even when the
  original fit and the reported mean and variance stay the same.
- `uncertainty_sha256` covers statistical noise, covariance, shared responses
  and bounded shifts. A shift on a prediction also names its theory in
  `active_biases`.
- `conditions_sha256` covers empirical premises, the definitions they use,
  conditioning and acceptance criteria. For a bound it distinguishes signed
  from absolute values, upper from lower limits and strict from inclusive
  inequalities. The candidate can change the predicted limit.

An import alias refers to the same input. Renaming a declaration or
substituting one from another module changes its identity, even when the
values agree.

You can change a candidate's predictions and parameter values while keeping
the same empirical question. Changing a coordinate supplied by `at` changes
the question. Equal scores alone cannot establish comparability. If a
receipt lacks the comparison inputs, rerun the study to record them.

Typical 2-model pattern:
1. Put shared artifacts and observables in `data_module.plumb`.
2. Create `model_a.plumb` and `model_b.plumb`, each doing `import data_module` and declaring `compare main_fit: my_obs ~ ...` with the same check name `main_fit`.
3. Run `plumb check model_a.plumb --out runs/a`, `plumb check model_b.plumb --out runs/b`, and `plumb compare runs/a/receipt.json runs/b/receipt.json`.

## What changed (`plumb diff`)

```sh
plumb diff runs/a/receipt.json runs/b/receipt.json --json
```

`compare`, `diff` and `replay` accept a receipt or the single attempt directory
containing it. They check the receipt format and digests before using it.
Receipts must include the Plumb build ID and executable hash. Keep a trusted
copy of the receipt. Its hashes detect inconsistent edits but cannot identify
the author.

`scientific` shows changes to the status, tested domain, assumptions,
observations and lineage, comparison inputs, measures, coverage, conflict evidence, refusals
and open goals. A conflict can persist while its witness changes.
`policy` reports changes to complexity and study admission separately.
`provenance` tracks identities such as the executable, inputs, locks and
external data reductions.
`packaging` covers the target path, parent, time and cache hits. Each change
gives an `area`, a JSON Pointer `path` and the `old` and `new` values where
present. `same_body` includes the compiled program's identity.

`comparison_refusals` explains failures for changed findings or a changed
standard library lock. It also flags missing comparison inputs, even when
the saved findings are identical. Use `plumb compare` to establish
comparability across all checks.

## Reproduce a locked attempt offline (`plumb replay`)

When creating a study, lock the workspace before saving the attempt.

```sh
plumb lock .
plumb check model.plumb --locked --out runs/a
plumb replay runs/a/receipt.json --json
```

Keep the exact Plumb executable, `plumb.lock`, sources and data alongside
the receipt. Have the pinned standard library data available locally in the
data cache or a `file://` mirror. Replay checks these identities and reruns
the study with fresh results, even in `serve`. It never fetches data over
the network, updates the lock or rewrites the attempt. It refuses runs
requiring Lean, Lake, CLASS or CAMB.

Relative targets resolve from the current directory. For a moved workspace
use `plumb replay runs/a --target /archive/model.plumb`. Supply `--std DIR`
for a custom standard library. Replay selects a named audit's recorded
`--case` automatically. If you originally supplied an external `--witness`
or `--fix` file, pass that option again with a byte-identical copy.

`status: "reproduced"` means the complete receipt body matched, including
any scientific conflict or blocked result. Time and cache hits do not enter
this test. `status: "mismatch"` includes both body hashes and the scientific
changes. A missing input, changed executable or unverified lock gives an
error before replay can establish a match.

## Find observations a theory has yet to address

`plumb discover` follows declared physical roles across the standard library,
including modules you did not import. It reads source declarations and axis
roles offline. It never evaluates a measurement, runs a solver, writes a
receipt or changes your audit. A path can cancel, fail its conditions or
require inputs the theory does not supply.

For example, save this as `star.plumb`. The 0.05 mag shift is illustrative.

<!-- plumb:check -->
```plumb
import std.astronomy.ladder.same_host (local_ladder.ceph_host_true_minus_gr)

theory shift {
  predict local_ladder.ceph_host_true_minus_gr = 0.05 mag
}
```

```sh
plumb discover star.plumb
plumb discover star.plumb --observation cchp_r24_ceph_minus_trgb --json
plumb discover --role local_ladder.ceph_host_true_minus_gr
```

The host correction enters a comparison between Cepheid and red giant
distances. The `n4258_stellar_contrast` rule also needs the Cepheid
correction at the anchor and the relative red giant correction. Equal
host and anchor corrections cancel. The full comparison and its seven-host
subset share observations. Counting both as independent would reuse data.

Use `plumb requirements --scope std.cosmology.same_host` to review the
conditions, then run `plumb audit star.plumb --scope std.cosmology.same_host`
when ready to evaluate the data. With only the host prediction the audit is
incomplete. Justify any extra assumption before adding it.

- Use `--theory NAME` to select one entry theory. With several theories,
  `--observation NAME` works backwards from one measurement and `--scope NAME`
  includes disconnected measurements and all scopes sharing its witness.
  Read `scope.members` to see which scopes were followed. Omit the file to search
  just the standard library by role, observation or scope. Qualify ambiguous
  names with `module::name`.
- A file adds its imports and the workspace's pinned vendor modules. Use
  `--include-workspace` to search other pinned sources too. The entry stays
  live. A local `--std` uses its source and axis pins. A source can contain
  inline values. Keep sealed observations outside the searched sources.
- In JSON, check `warnings`, `workspace_modules`, `catalogue_sha256` and
  `std_lock_sha256` for the search boundary. Each theory lists its seeds,
  unconnected roles and candidates. Look up units, coordinates and source
  locations in `quantities`, and assumption statements in `premises`.
  Each rule includes the source expression for the matching output.
  Inspect `rules`, `missing_predictions`,
  `alternatives`, `requires` and `next`. Follow `open_responses` to the
  missing physical links. These links can point to possible observations
  even when no formula reaches them. `--scope` limits questions to the
  selected scope and its linked scopes. With alternative routes, missing
  roles are possible inputs across those routes. `overlap` flags common
  declared origins or value references within the results. An empty overlap
  list cannot establish independence. Use the checker to verify a joint fit.
- A search resolves names without checking numerical validity. It can miss
  dependencies outside the catalogue, behind undeclared physical links or
  in omitted modules. An empty list gives no scientific verdict.

### Choose what the model needs to supply

Start with `plumb discover star.plumb --json`. Read each theory's
`matching_scopes` to find a referee by name. Its `matches` identify the
observations returned by this search. Check `other_observations` and `open`
before committing to a test. Run `discover` again with `--scope` to include
the other observations that share the test, even if your change misses them.

Read one candidate's `routes` **one at a time**. Each route covers all the
measurement roles together. In the example, the anchor and red giant shifts
are needed together. If an alternative rule used a different input, that
input would belong to a separate route. The flat `missing_predictions` list
can include inputs from several routes and outputs of missing responses.

- `uses_seeds` shows which starting roles the route actually visits. A
  direct prediction can bypass a rule that would otherwise carry the change.
- `add_predictions` lists quantities to derive. Look up their units and
  coordinates in `quantities`. `define_responses` identifies questions in
  `open_responses` that need a physical law or a measurement model.
- `via_rules` maps each output to its proposed rule. Read the expressions,
  validity conditions and `review_premises`. A route grants no assumptions
  and cannot resolve an open question or choose between ambiguous rules.
- `route_limits` reports cycles, missing roles and search limits. Plumb
  follows at most six links per path, keeps up to 64 alternatives at a
  time and tries up to 16,384 route steps per observation. Treat a limited
  search as partial. A completed route still needs a full audit.

## Start from an observation

`plumb coverage` runs a full audit of each selected theory on the same
loaded sources and data. For example, the incomplete `star.plumb` above
should give a blocked comparison and a missing prediction.

```sh
plumb coverage star.plumb --scope std.cosmology.same_host --json
plumb coverage star.plumb --scope std.cosmology.same_host \
  --observation cchp_r24_ceph_minus_trgb
```

All theories declared in the entry run by default. Repeat `--theory NAME`
to select a subset or name imported theories. Each run searches the theory's
declared domain. To run a named audit with fixed coordinates or a supplied
witness, use `audit --case` separately. Coverage can read measurement data.
Use `discover` for a source-only search.

- `snapshot_sha256` identifies the shared inputs before selecting a theory.
  Each theory has its own `requirements.provenance`, `audit_summary`,
  `requirements.open_goals` and `findings`. Look up the tested domain,
  premises, observed lineage, active biases and actual bridge there.
- `observations` maps a symbol and theory to the blocks that mention it.
  `declared` and `observed` can differ after a replacement or a joint test.
  An empty list means the theory's audit omitted this observation.
  `--observation` filters this index after evaluation. It never drops
  other evidence or changes a budget.
- `block_result` belongs to the whole block. Two checks may each admit a
  different parameter value while `global_joint` finds a conflict.
  `joint_excluded` marks blocks left out of that joint test. When a core
  was reported, `primary_core_member` indicates membership. A null value
  means there was no reported primary core. Read `conflict_core.minimal`,
  `conflict_cores.complete` and the other measures on the finding before
  drawing conclusions about minimality or other possible cores. A conflict
  alone does not identify a faulty observation or a cause.

### Find predictions to revisit

When a theory conflicts with observations, read `theories[NAME].revision`
in the `coverage` result. The [timing example](02-quickstart.md#find-an-experiment-offline)
shows why the other observations matter even when one discrepancy seems
easy to fix.

- `cores` traces each reported minimal group of conflicting observations
  through the rules used in its audit to the predictions that feed it.
  A joint conflict can involve observations that pass separately.
- Each entry in `alternatives` is one set of predictions to investigate
  together. It reaches every traced group. Removing any member would
  miss at least one group. For example, two failed checks might both
  read a clock correction and each read a separate travel time. Revisit
  the correction or revisit both travel times.
- Under `predictions`, `supplied_by` identifies the definitions, including
  inherited ones. `recheck` lists observations using the prediction on
  traced routes, including observations that passed. These are leads for
  a change to the model with the evidence, rules and test budgets fixed.
  A dependency can cancel, and a proposed change can create a new conflict.
  Derive the new prediction and audit the **whole scope** again.
- `incomplete_core_search` identifies blocks where more conflicts may
  exist. `alternatives_limited` flags a partial search for changes among
  the reported groups. The search keeps at most 32 sets and explores at
  most 4,096 sets. If a conflict has no proved minimal group or no unique
  trace to the candidate, `untraced_conflicts` explains why Plumb withholds
  the combined suggestions. This can happen when a fixed control fails.

## Compare a future prediction

Suppose two models can both reproduce the calibration data. A proposed
measurement could distinguish them if their predictions remain apart
after fitting those data and allowing every declared shift. Declare the
proposed statistic as a scalar `role`. Leave its measurement out of the
audit. For example, save this illustrative referee as `lab.plumb`.

```plumb
role history: mag
role future: mag
bounded host_error: abs(delta) <= 0.003 mag
measurement training: history = 0 +- 0.001 mag
scope known { check base: training accept chi2 <= 1 }
```

Save the models as `models.plumb` in the same directory. Here the
contrast of two groups is sensitive to a shift of twice the per-group
allowance. The numbers are hypothetical.

```plumb
import lab
theory uniform {
  predict history = 0 mag
  predict future = 0 mag shared host_error along 2
}
theory varying {
  param x: mag in [-0.01 mag, 0.01 mag]
  predict history = x
  predict future = x + 0.02 mag shared host_error along 2
}
```

```sh
plumb lock
plumb coverage models.plumb --scope known --forecast future --locked --json
```

Use `--theory A --theory B` when there are more than two theories.
Both must have complete, accepted audits on the same empirical questions.
Plumb compares the rows, values, lineage, conditions, limits, noise and
active biases using the receipt comparison checks. For example, a theory
that uses a summary and another that uses its underlying data may both pass
the same named scope. In that case `forecast.evidence_mismatches` identifies
the affected blocks. Each prediction remains visible, while the comparison
is unresolved and no power calculation or commitment is available.

The prediction records the
actual role, unit, rule path, premises, parameter boxes, nominal enclosure,
bounded loadings, outer enclosure and any verified points. The old fit
constrains `x` here. `narrowed_by` identifies a finding whose feasible
bounds tightened a declared box. If Plumb cannot safely tighten a box,
it retains the whole range. Separate coordinates can remain correlated.
The outer enclosure need not be attainable at its edges.

When Plumb proves that a scalar expression is a constant plus a weighted
sum of the model's parameters, `affine` reports its exact `intercept` and
`coefficients`. Each coefficient gives the change in the reading's unit
per unit of that parameter. Plumb combines repeated occurrences before
bounding the expression over the parameter box. If the algebra cannot
establish this form, Plumb retains the ordinary interval calculation.

Read `forecast.comparison.result`.

- `separated` gives the higher prediction and a positive lower bound
  `gap_lower` in the role's unit. The calculation allows each model its
  own adverse shifts and adds repeated loadings of one systematic coherently.
- `overlap` supplies a common value, zero-based `point_indices` into
  each prediction's `points` and the corresponding signed `adjustments`.
  These reproduce the overlap at specific parameter assignments even
  when other assignments would distinguish the models.
- `unresolved` can mean the outer bounds intersect but no common value
  was verified. Plumb tries recorded coordinates and a limited set of
  points for unprobed parameters. It withholds a constructive overlap
  if that would reuse a fitted systematic with an unknown displacement.
  Check `unavailable` for missing predictions, failed audits, invalid
  units, unmet rule requirements or unsupported calculations.

At a verified parameter point, `value` can be an exact number or a
numerical enclosure `{lo, hi}`, for example after a logarithm. If the
centre lies in $[l,u]$ and the available shifts cover $[-R,R]$, every
centre can reach a target in $[u-R,l+R]$, subject to strict bounds.
Plumb needs a common target in both models' reachable ranges. An empty
range leaves this proof unavailable. It never rounds a centre to get a match.

An adjustment is either an exact signed number or has a `per_unit_gap`
factor and a certified `range`. Multiply each factor by the common target
minus that model's actual centre. All adjustments for one model use the
same gap. Picking values independently from their ranges can give an
incorrect prediction.

The result describes a scalar statistic conditional on the equations and
ranges. Supply a scalar reduction first for roles with coordinates. A
positive gap alone establishes neither usable precision nor a fresh sample.

### Find a discriminating measurement

If you have competing explanations but no preferred measurement, ask Plumb
to search. Use the same models and referee as above.

```sh
plumb coverage models.plumb --scope known --suggest
plumb coverage models.plumb --scope known --suggest --size 0.005 --power 0.90 --json
```

Here `history` is already measured and the predictions can agree. Plumb
suggests `lab::future` because the prediction ranges stay apart. The search
uses inherited predictions, connected rules and typed open questions
in the loaded modules. Try `discover` first to find relevant observations
outside those modules. As with ordinary `coverage`, only use development
inputs. Keep unopened outcomes separate.

Read `suggestions` in the JSON result.

1. Review `excluded` for failed or incomplete audits and `different_evidence`
   for incompatible comparisons. Only `comparable_pairs` can support a test.
   A surviving model alone cannot establish separation. Check
   `study_limits_exceeded` separately. A model can fit the data and still
   exceed a [study limit](#study-admission) on free parameters or price.
2. Inspect `shortlist`. Each step picks the role separating the most
   remaining pairs. Ties favour a role with a known observation, then one
   outside the audit, then canonical name. This greedy order need not give
   the smallest or cheapest experiment. The search makes no comparison of
   gap sizes across units.
3. Look up each entry in `roles` or `differences`. Read its `study_target`,
   which uses the names visible in the model file. Import the role if
   this field is null. For a difference, inspect each role in `components`.
   Read the description, `observations`,
   those already `audited`, and `next`. A role with no known measurement
   still needs an observing procedure. An existing observation may reuse
   fitted data. Neither case establishes independence.
4. Check `predictions`, `unavailable` and `comparisons`, even for roles
   outside the shortlist. A pair in `unseparated_pairs` can have a verified
   overlap, unresolved bounds or a missing prediction. Two different
   measurements may each have an overlap witness at different parameter
   values. This does not establish joint overlap.
5. Follow the IDs in a role's `open_responses` to `suggestions.open_responses`.
   A physical question asks how a system changes. A measurement question
   asks how that change reaches the reported value. Each entry gives the
   question, inputs, output and required premises. One connected input
   suffices to show a question, including through later rules. A question
   supplies no equation, permission or forecast. A different, complete
   route can still support a prediction. Use `discover` to inspect the
   alternatives before deciding which relationship to investigate.

For pairs still unseparated, Plumb looks for two scalar roles with
identical declared units and a nonzero, same-sign loading on the same
bounded systematic or the same varying parameter in a surviving model.
The parameter search needs a proved affine form for both roles.
Plumb tries their difference as a
[paired measurement](#find-a-control-that-cancels-a-shared-error), then
extends the shortlist for the remaining pairs. Read `difference_search_limited`
if there are many candidate controls. The search checks up to 512 differences.
You can check any particular pair with `--forecast A --minus B`.

For a certified gap $g$, an extra symmetric bias of $g/2$ per model makes
the two outer envelopes touch. Keep any extra allowance strictly below
`extra_bias_contact_per_model` to preserve a positive gap. Supply both
`--size` and `--power` for a one-sided Gaussian test of **one pair**.
With no extra bias, `sufficient_standard_error` is a conservative limit on
the standard error of the entire statistic in the role's unit. It divides
$g$ by an upper bound on the sum of the two normal quantiles. The two
allowances cannot be spent together. Use a study to check noise, extra
bias and repeated measurements together. The size applies to a
preselected test. Selection after seeing outcomes or testing several
pairs needs its own statistical treatment.

## Check a proposed experiment

Use `plumb forecast` to evaluate a preselected linear statistic. An agent
can search for a design externally and submit its weights and assumptions
for verification. Use the models and lab above. Save this separate study
as `study.plumb`, run `plumb lock` again, then run
`plumb forecast models.plumb --study study.plumb --locked --json`.
The old sample and the new labels are illustrative.

```plumb
study followup {
  datasets ["calibration run", "new run"]
  reviewed lab.training
  identity lab.training = ["calibration run"]
  forecast future against known {
    null uniform
    alternative varying
    unit "mag"
    sample "second" uses ["new run"]
    selection "One target and one control chosen before observing the new run"
    row "target" weight 1
    row "control" weight -1
    constraint "keep the target" along [1, 0] = 1 multiplier 2
    constraint "cancel a common offset" along [1, 1] = 0 multiplier -1
    bias 0
    effect "common offset" bound 1 along [1, 1]
    gaussian independent sigma 0.001 repeats 1
    size 0.005 power 0.90
  }
}
```

The forecast role is the predicted **mean of the whole statistic**
$L=\sum_i c_i Y_i$. The study declares how to compute it from the
measurement rows. Establish the physical identification of this statistic
with the role before using the result. The unit must match exactly.
If a prediction averages a typed data table, the table appears in
`inputs` even when the calculation goes through a helper. Map it to its
development datasets with `identity` so the sample review can check reuse.
Weights, loadings and limits accept decimals or fractions. Row order sets
the order for weight constraints, effect loadings and correlation matrices.

### Find a control that cancels a shared error

Suppose the clock can shift two readings by up to one second. The two
models predict the same reference reading and differ by one second on
the signal channel. Each individual reading admits a common value. If
the **same** clock error enters both channels equally, the difference
removes it. With two separate errors of the same size, the difference
can move by two seconds in either direction.

The [laboratory starter](02-quickstart.md#find-an-experiment-offline)
demonstrates this search. After `--suggest` finds the control, inspect
the pair with `plumb coverage models.plumb --scope bench --theory common
--theory delayed --forecast echo --minus reference --json`. In a study,
use `forecast echo - reference against bench`. Give exactly two rows,
`row "echo" weight 1` and `row "reference" weight -1`. Use the role names
as written in the forecast. This binds the sign to the correct reading
when the CSV is scored, regardless of row order.

Plumb checks each role under the same audit. For each shared systematic
it subtracts the signed loadings before bounding the result. For two
affine predictions it also subtracts each parameter's coefficients before
using its range. For example, if the model predicts `offset + 1 s` and
`offset`, the contrast is exactly one second for every allowed offset.
Read `component_loadings` and the resulting `coefficient` under `biases`
and `affine.coefficients`. Independent symbols stay separate.

Other expressions use interval subtraction, which can lose dependence.
Agreement at sampled points cannot prove cancellation throughout the box.
An overlap witness must use the same parameter assignment for both
channels. Check the physical basis of each shared error and the statistical
correlation separately. A common deterministic error does not imply
perfectly correlated statistical noise.

Data used by either prediction enter sample review. Since a difference
labels its rows by role, those labels cannot exclude reuse of a catalogue
object. Plumb flags `unverified_object_catalogues` and treats a matching
release as shared. Confirm the sample independently before interpreting
a result as a new prediction.

### Verify weights chosen outside Plumb

Each optional `constraint` is an exact dot product of a coefficient row
with the submitted weights. Together they specify $Ac=b$. For example,
require the target shares to sum to one, or a selected covariate to have
equal weighted means in two groups. A wrong sum blocks the design.
`design.forecast.weight_check` reports `feasible` for verified equalities
alone and `no_constraints` when no equalities were supplied.

To certify minimum variance, give each equality a `multiplier`. Plumb checks
$A^T\lambda=Rc$ exactly for the stated correlation matrix $R$. Independent
noise uses the identity. The example gives $2(1,0)-(1,1)=(1,-1)$.
Any feasible perturbation $d$ satisfies $Ad=0$, so the change in variance
factor is $d^TRd\ge0$. This gives `minimum_variance` even for singular $R$.

With `arbitrary` correlations, certify `minimum_worst_case_variance`
by making $A^T\lambda$ equal the sign of each nonzero weight and lie in
$[-1,1]$ on zero weights. Its dot product with any feasible vector is
$\lambda^T b$, a lower bound on the sum of absolute weights. The submitted
weights attain that bound. These certificates cover only variance on the
specified rows under the declared equalities. Changing target selection,
bias sensitivity or the predicted signal can change the best experiment.

### Interpret precision and sample overlap

- `bias B` adds an independent worst-case allowance of $B$ per row **under
  each explanation**. The allowance on $L$ is $B\sum_i|c_i|$ per model.
  An `effect` adds one signed shift shared across rows. For loadings $d_i$
  and bound $D$ it adds $D|\sum_i c_i d_i|$. Here the common offset cancels.
  These terms are additional to any `shared` shifts already in the models.
  Never enter the same uncertainty twice. Repetition leaves these bounds
  unchanged. To test selection sensitivity, supply justified responses or
  run separate designs with the alternative rows, weights and predictions.
- `sigma` is the common marginal standard deviation of one row in one run.
  `repeats n` means the mean of $n$ independent repetitions of the entire
  experiment. For jointly Gaussian errors the variance factor is
  $\sum_i c_i^2$ with `independent`, $(\sum_i |c_i|)^2$ as an upper bound
  with `arbitrary` correlations, or $c^T R c$ with, for example,
  `gaussian correlation [[1, 1/2], [1/2, 1]] sigma 0.001 repeats 1`.
  The matrix must be symmetric positive semidefinite with unit diagonal.
- `size` sets the one-sided false rejection limit for the null. The
  direction follows the separated prediction ranges. With standard error
  at most $s$ and an alternative above the null, reject strictly above the
  upper null mean plus $z_{1-\alpha}s$. Reverse the inequality for a
  lower alternative. Plumb encloses the standard normal quantiles via the
  one-degree chi-square distribution. A remaining gap of at least
  $(z_{1-\alpha}+z_{\mathrm{power}})s$ suffices.
- `power.verdict` is `sufficient`, `precision_shortfall`,
  `indistinguishable_pair` or `unresolved`. A shortfall refers to the
  conservative envelopes. It cannot establish impossibility for tighter
  physical models. `sufficient_repeats` is for this fixed design.
  `minimum_repeats_for_envelopes` appears when both quantile bounds give
  the same count. A null `sufficient_sigma` on a separated test means the
  design's noise cancels exactly. Use the exact rational limits in JSON.
- `power.row_bias_limits` varies only the per-row `bias`. All signed
  effects and model uncertainties stay in place. If the remaining mean
  gap at zero row bias is $g>0$, the outer ranges touch at
  `contact` $= g/(2\sum_i |c_i|)$. At this precision and repeat count,
  `sufficient` also reserves the noise margin for the requested power.
  Use a bias at or below that limit when `inclusive` is true. With zero
  noise the means must remain strictly separated. A null `sufficient`
  means the calculation supplies no such budget. The entire field is null
  if the ranges already intersect at zero row bias. Touching outer ranges
  alone cannot prove that two explanations coincide.
- `sample.status` is `reused` for a shared declared dataset family or
  overlapping release rows, `unknown` for missing reviews or possible
  common objects, and `no_declared_overlap` otherwise. Declare all previous
  fits and [map the observation inputs](05-composition-and-ladders.md#check-whether-a-conflict-reuses-fit-data).
  Include data read through the predictions. The selection text, linkage
  of row identities, physical response and noise assumptions require review.
  Absence of declared overlap cannot prove independence or blinding.

### Commit a forecast and score a new sample

Before accessing the measurements, check the sample review and power
separately. Save the design and both prior audits to a **new** directory.

```sh
plumb forecast models.plumb --study study.plumb --locked --out frozen
digest=$(cat frozen/commitment.sha256)
plumb forecast models.plumb --study study.plumb --locked --verify "$digest"
```

The digest binds the Plumb build, study, loaded sources and evidence,
audit results, sample review, predictions and design calculations. Keep
the original build, workspace, locks, raw inputs and settings for replay.
`frozen/sources/` holds text copies for inspection. `forecast.json`
is a report. Verification recomputes the result from the original inputs.
`null/receipt.json` and `alternative/receipt.json` can each be replayed.
Treat the directory as incomplete until `commitment.sha256` exists.

Record the digest independently with a time and data access policy before
unblinding. A local digest cannot establish priority, blinding or independence.
A reused sample or an inconclusive design can also be committed. Inspect
`sample.status` and `power.verdict` before interpreting the score.

For the example above, save these synthetic outcomes as `measured.csv`.

```csv
release,row,repeat,unit,value
second,control,1,mag,0.101
second,target,1,mag,0.121
```

```sh
plumb forecast models.plumb --study study.plumb --locked --verify "$digest" --outcomes measured.csv --json
```

Keep outcome files separate from all development inputs. Plumb checks
the commitment before reading the scoring file and rejects byte-identical
reuse of a recorded data artifact. Relabelled or transformed data still
need a provenance review. Supply exactly one value for each planned row
and repetition (numbered from 1), using the declared release and unit.
The score records the outcome digest and the mean of the repeated
statistics. Here the target minus control is 0.020 mag.

`score.decision` applies the precommitted one-sided test. Without a
separated pair it reads `no_directional_test`. For each explanation
`within_prediction_region` also checks a two-sided region, expanding
its mean bounds by the normal margin at half the stated size per tail.
Both explanations can miss. Rejecting the null alone cannot establish
the alternative. These are individual checks without a correction for
multiple tests.

## Inspect a theory and trace an edit

Use `plumb expand candidate.plumb --theory trial` to see the parameter boxes,
definitions, predictions and premises of `trial`. Omit `--theory` to list all
resolved theories. To plan an edit, run
`plumb impact candidate.plumb --symbol trial.offset`. Names, imported aliases
and exact graph IDs work as selectors. Qualify an ambiguous member with its
theory name.

Both commands check the current inputs with native methods. They do not write
receipts or launch Lean, CLASS or CAMB. A proof needing an external checker
remains blocked. If a solver binding needs external evidence, the result
includes `missing_backend_evidence` and omits findings for that run.
Exit code `0` means the inspection succeeded, even if a current check found
a conflict. Invalid input and unknown or ambiguous selectors exit with `2`.
Use `--offline` to disable standard-library data downloads.

With `--json`, both results contain `entry`, `theories` and `graph`.

- Each theory lists `parameters`, `definitions` and `predictions`. A member
  has `name`, `node`, `status` (`declared`, `inherited` or `overridden`),
  `declared_by` and optional `mixin` and `overrides` IDs. `assumes` lists
  theory grants. `premises` also follows effective members' dependencies.
  `--theory` filters this list of theories and keeps the program graph available.
- A role's `coordinates` list names its physical axes and their expected
  units. The same signature appears under the observation in
  `plumb requirements --json`. A manifest can publish `elapsed=250 ms`
  and map `elapsed` to a time coordinate `t`. Under the axis row's
  `components`, `name` is then `t`, `source_key` is `elapsed` and the
  coherent value is 1/4 second. Follow `coordinate_role` edges to the
  definitions behind those bindings.
- Index `graph.nodes` by `id`. Each node has `name`, `aliases`, `kind`,
  `location` and kind-specific fields. A `quantity` can carry the written
  `source`, resolved `expression`, `ty`, `dimension`, `unit`, `role` or
  `axes`. A computed `coherent_value` is an exact `coefficient` times
  π raised to `pi_power`, or an enclosure with `lo` and `hi`. For an
  observation it describes the value stage, before transforms and noise.
  Follow `stages` in order. Fit results carry `factor` when available.
  An obligation's `finding.assumptions` gives its current premise ledger,
  including any discharges. A Lean claim's `external` field identifies the
  sidecar or the Lake project, module and theorem it requests. Follow
  `evidence` edges to the pinned files.
- Each `graph.edges` item has `from`, `to`, `kind`, `dependency` and
  `location`. A dependency points from a consumer to its input. Other links
  record structure such as containment and overrides. Locations give `file`,
  zero-based UTF-8 byte offsets `start_byte` and `end_byte`, and one-based
  `line`, `column`, `end_line` and `end_column` in Unicode characters. Ends
  are exclusive. A generated item may have a null location.
- Impact returns the reverse graph slice, an empty `theories` list and
  `impact`. From `impact.symbol`, each `possible` entry gives `id`,
  `distance` and the preceding ID `via`. A direct declaration edit also
  follows reverse `inherits` and `discharge_target` links to inherited copies
  and claims targeting that premise. Each copy reads its own theory's inputs.
  Selecting a whole theory follows `extends` to its descendants.
  `obligations` lists dependent checks. `currently_evaluated` lists those
  with an evaluated `finding` on the current inputs, including conflicts.
  `change_evaluated` is false. Resolve metadata IDs outside the slice, such
  as a quantity's role, in the full `expand` graph. Rerun the check after
  editing to find out what changed.

## A long-lived checker for agents (`plumb serve`)

In a notebook, use the [Python](https://github.com/plumblang/plumb/tree/main/integrations/python)
or [Julia](https://github.com/plumblang/plumb/tree/main/integrations/julia)
client to check files, run named audits or reuse one offline checker across
trials. Both return Plumb's JSON.

An agent iterating on a module can keep one `plumb serve` process open instead
of starting `plumb` for every check. The server reads one JSON request per line
on standard input and writes exactly one JSON response line per request to
standard output, in order. It exits with code `0` when standard input closes.
Relative paths resolve against the server's working directory.

```json
{"id": 1, "method": "check", "params": {"target": "audit.plumb"}}
{"id": 1, "exit_code": 0, "result": {"axiom_summary": {...}, "diagnostics": [], "findings": {"rvm_fits": {...}, ...}, ...}, "modules": {"reused": 1, "checked": 0, "obligations_reused": 2, "baseline_replays_reused": 0}, "artifacts": {"read": 0, "reused": 0, "hashed": 0, "decoded": 0}}
```

The response's `result` is the same JSON value that the matching command prints
with `--json`, written on one line, and `exit_code` is the code that command
would exit with. A
command that fails before producing JSON output, such as `show` with an
unknown name, answers with a `message` instead of a `result`, and
`invalidate` answers with only its `id` and `exit_code`. Plumb re-reads
every file a request touches in full, so an edit is always seen by the next
request, and each verdict is identical to a fresh command-line run. A data
file whose bytes are identical to the last read is not hashed or decoded
again, whatever its modification time.

`expand` and `impact` can reuse the most recent inspection in memory after
the server verifies the same sources, data and witness pins. Files with
named audits spanning different scopes are inspected afresh. Set
`no_cache` to true to bypass reuse.

| `method` | `params` | Matches |
| --- | --- | --- |
| `check` | `target`, optional `std`, `locked`, `no_cache`, `out`, `force`, `parent`, `deny` | `plumb --json check` |
| `audit` | the `check` parameters plus optional `theory`, `scope`, `witness`, `fix`, `class`, `class_sha256`, `camb`, `camb_sha256`, `camb_template_sha256` | `plumb --json audit` |
| `requirements` | `scope` alone or `target` with optional `case` or `theory` and `scope`. Both forms accept `std`, `locked`, `offline`, `no_cache`. | `plumb --json requirements` |
| `why` | `target`, `obligation`. For a live run, the optional `requirements` parameters also apply. | `plumb --json why` |
| `goals` | `target`, optional `theory`, `scope`, `std`, `locked`, `no_cache` | `plumb --json goals` |
| `axioms` | `target`, optional `theory`, `scope`, `obligation`, `std`, `locked`, `no_cache` | `plumb --json axioms` |
| `expand` | `target`, optional `theory`, `std`, `locked`, `offline`, `no_cache` | `plumb --json expand` |
| `forecast` | `target`, `study` and optional `verify` (digest), `outcomes` (CSV, requires `verify`), `std`, `locked`, `offline`, `no_cache` | `plumb --json forecast` |
| `coverage` | `target`, `scope` and optional `theories` (array), `observation`, `forecast` (role, optional `minus` role) or `suggest` (boolean, optionally with `size` and `power` as strings), `std`, `locked`, `offline`, `no_cache` | `plumb --json coverage` |
| `discover` | optional `target`, `theory`, `role`, `observation`, `scope`, `std`, `include_workspace` | `plumb --json discover` |
| `impact` | `target`, `symbol`, optional `std`, `locked`, `offline`, `no_cache` | `plumb --json impact` |
| `show` | `target`: a receipt, checker, module or scope | `plumb --json show` |
| `compare` | `left`, `right` | `plumb --json compare` |
| `diff` | `old`, `new` | `plumb --json diff` |
| `replay` | `receipt`, optional `target`, `std`, `witness`, `fix` | `plumb --json replay` |
| `invalidate` | none | Drops the inspection graph, checked module results, baseline replays, covariance certificates and data files held in memory; the private cache is untouched. |

Flags are booleans, `deny` is a list of `--deny` filters, and `force`
requires `out`. As on the command line, `class_sha256` requires `class`,
`camb_sha256` and `camb_template_sha256` require `camb`, and a backend cannot
be combined with the other backend, `witness` or `fix`. `no_cache` evaluates that request without any cached result
in memory or in the private cache, as `--no-cache` does; the server also
verifies its built-in standard library in full before the first such request.
`params` is a JSON object. An `id` is a whole number from 0 to 2^64 − 1 or a
string and is echoed back unchanged. For `check`, `audit`, `coverage`, `forecast`, `requirements`,
live `why`, `goals` and `axioms`, `modules` counts the
imported modules whose checked results were `reused` or freshly `checked`,
the upstream claims and fits whose results were reused from them
(`obligations_reused`), and the audit-summary baseline replays reused across
audits (`baseline_replays_reused`), and `artifacts` counts the data files
`read`, those whose bytes were `reused` unchanged, those `hashed` because they
were new or changed, and the FITS selections `decoded`; a `no_cache` request or
one that fails has neither `modules` nor `artifacts`. Editing only the claims
and comparisons of the module you check reuses the results of the modules it
imports, and auditing against the same frozen scope reuses its baseline replay.

A request that cannot be served gets a structured error, and the server keeps
running:

```json
{"id": 2, "error": {"code": "invalid_params", "message": "params: unknown field `scopes` ..."}}
```

| `code` | Cause |
| --- | --- |
| `parse_error` | The line is not UTF-8 JSON. The `id` is `null`. |
| `invalid_request` | The request is not a JSON object, or has an unknown `method`, an unknown or duplicate key, or a missing or invalid `id`. The `id` is echoed only when the request is otherwise a well-formed object without duplicate keys. |
| `invalid_params` | `params` is not an object, or a parameter is unknown, missing, of the wrong type or inconsistent. |
| `internal_error` | The checker stopped while answering this request, which is a Plumb bug. The server restarts it with nothing held in memory and answers later requests as a new server would. |

## CLI Reference & Exit Codes

Use `--json` for machine-readable CLI output. On `check`, `audit`, `discover`, `coverage`, `forecast`, `requirements`, `why`, `expand`, `impact`, `goals` and `axioms`, static errors (syntax, type, audit-policy, lock, or validation errors) emit a structured JSON error report (`status: "error"`, `exit_code: 2` — or `3` for I/O/internal failures — and `diagnostics: [...]`) to stdout and commands with a diagnostic output directory also write `<dir>/diagnostics.json` atomically. For `forecast`, `--out` saves only a successful prospective evaluation and is available only on the CLI.

| Command | Purpose |
| --- | --- |
| `plumb init [dir] [--template basic \| data \| audit \| laboratory \| lean]` | Create a starter project. |
| `plumb check <file.plumb> [--locked] [--out <dir>] [--force]` | Run a module's checks. Use `--locked` to verify pinned inputs and `--force` to replace an existing output attempt. |
| `plumb audit <file.plumb> --scope <name> [--theory <name>] [--locked] [--out <dir>] [--force]` | Test a theory against a frozen scope and emit `audit_summary`. |
| `plumb requirements [file.plumb] [--case <name> \| --theory <name> --scope <name>]` | Inspect a frozen scope with `--scope` alone or list a candidate's obligations, bridges and open goals. Add `--template` to `--scope` alone for an unfilled scalar candidate on stdout. |
| `plumb why <receipt.json \| file.plumb> --obligation <id>` | Explain an exact finding and trace its blockers. A live run also accepts `--case` or `--theory` and `--scope`. |
| `plumb goals <file.plumb> [--scope <name>] [--theory <name>] [--locked]` | List the open goals of a check or audit, grouped by kind. With `--json`, print `{"status": ..., "open_goals": [...]}`. |
| `plumb parity <file.plumb> --theory <name> --scope <name> --points <file.json> [--locked] [--std <dir>]` | Export exact per-block $\chi^2$ and Gaussian log-likelihood at fixed parameter points for external MCMC/fitter parity checks. |
| `plumb fmt <file.plumb>... [--check] [--std <dir>]` | Format one or more `.plumb` modules into canonical layout. |
| `plumb library pack <name> [--out <tar>]` | Export a locked library with its dependencies and report the archive SHA-256. |
| `plumb library list [name] [--from <source>] [--sha256 <hex>]` | Inspect an installed library, locked folder or tar. Verify an archive against a trusted digest before reading it. |
| `plumb library add <name> <source> [--sha256 <hex>]` | Install from a local folder or tar. Only archives accept `--sha256`. Review the local scope before `plumb lock --review-libraries`. |
| `plumb lock [path] [--check \| --review-libraries] [--std <dir>]` | Generate or verify `plumb.lock` (or `std/lock.json` for `std`), automatically pinning referenced `.lean` proofs and local Lake inputs. |
| `plumb validate [path]` | Verify lockfiles, strict JSON schemas, every module, and every `expect`. |
| `plumb axioms <file.plumb> [--theory <name>] [--scope <name>] [--obligation <name>] [--locked]` | Group the assumptions a module, audit or obligation rests on into discharged, postulates, empirical floor, open premises and tested domain. |
| `plumb trace <receipt.json> [--obligation <name>]` | Print the full transitive assumption, bias, and discharged-premise/Lean-axiom chain for a receipt. |
| `plumb compare <left.json> <right.json>` | Run the comparability gate across two receipts. |
| `plumb diff <old.json> <new.json>` | Describe changes to evidence, study policy, provenance and packaging. |
| `plumb replay <receipt.json> [--target <file.plumb>]` | Verify a locked attempt offline with fresh results. |
| `plumb expand <file.plumb> [--theory <name>]` | Inspect resolved theories, quantities and dependencies. |
| `plumb forecast <file.plumb> --study <study.plumb>` | Verify a prospective Gaussian test, its power and declared sample overlap. |
| `plumb coverage <file.plumb> --scope <name>` | Audit the selected theories on a shared input snapshot and index their results by observation. |
| `plumb discover [file.plumb]` | Find related observations and missing inputs. Search by `--role`, `--observation` or `--scope`. |
| `plumb impact <file.plumb> --symbol <name>` | Trace possible dependents and inspect their current findings. |
| `plumb show <receipt.json \| checker \| module \| scope>` | Inspect a receipt, checker, standard library module or scope. |
| `plumb list <units \| roles \| modules \| scopes \| checkers> [--filter <q>]` | List entries, optionally filtering by substring. |
| `plumb explain <CODE>` | Explain a diagnostic code (e.g., `plumb explain P0315`). |
| `plumb lean goal <file.plumb> [--claim <name>]` | Print the Plumb-generated Lean 4 theorem target for the selected claim. |
| `plumb lean init <file.plumb> --claim <name> [--force]` | Scaffold a sidecar `.lean` proof file for a `by lean "..."` claim. |
| `plumb cache status` | Show the private cache location, build ID, and cached entry counts. |
| `plumb cache clean [--all]` | Clear cached certificates, scope packs, checked module results, and audit results (add `--all` to also clear cached Lean proof builds). |
| `plumb data fetch [--all \| <module>...]` | Download and verify pinned standard-library data files into the local cache (`--all` fetches every file; naming modules or scopes fetches only their dependencies). |
| `plumb data path` | Print the local content-addressed data cache directory (`--json` includes configured mirrors and cached totals). |
| `plumb data clean` | Clear downloaded standard-library data files from the local cache. |
| `plumb doctor [--lean]` | Show Plumb’s version. Use `--lean` for backend and cache diagnostics. The JSON report includes those diagnostics with either spelling. |
| `plumb doc [topic \| module \| --all \| --search <q> \| --llms]` | Read or search the guide and print standard library modules. `plumb doc units` lists every unit with its std.core scale and authority. |
| `plumb lsp` | Start the editor language server over standard input and output. See the [editor setup](../editors/README.md). |
| `plumb serve` | Answer verification and inspection requests as JSON lines over standard input and output, keeping checked modules warm between requests. See [above](#a-long-lived-checker-for-agents-plumb-serve). |

Use `plumb show <scope>` for a scope's observations and budgets.
`plumb doc <name>` prints the module when that name also identifies a module.

### Filtering outcomes

Use repeatable `--deny` filters on `plumb check` or `plumb audit`.
Any match gives exit code `1`. The report and receipt remain unchanged.
The same names work in the `deny` array of `plumb serve`.

```sh
plumb audit candidate.plumb --scope std.cosmology.expansion --deny empirical_conflict --deny undetermined --deny policy_rejected
```

| Filter | Matches |
| --- | --- |
| `conflict`, `blocked`, `unassessed`, `out_of_scope`, `non_identifiable` | A finding with that disposition. |
| `contradicted`, `incomplete`, `unaffected`, `accommodation` | The primary or any secondary scientific status. |
| `unresolved`, `systematics_limited` | A finding or any scientific status with that result. |
| `empirical_conflict`, `undetermined` | The corresponding `audit_summary.empirical` result. |
| `unused_parameters` | At least one unused added parameter. |
| `surplus_inconclusive` | At least one baseline has an inconclusive parameter, even alongside confirmed accommodation. |
| `open_premises` | A nonzero open premise count in `axiom_summary`. |
| `policy_rejected` | Any failed study limit, including a companion's limit. |
| `price_exceeded`, `free_parameters_exceeded` | A failed limit on the selected metric in any active scope. |

The example requires empirical agreement and enforces any declared study
limits. Agreement can still depend on bounded systematics, accommodate
a baseline conflict or rest on open premises. Add the corresponding
filters when a study requires those checks too.

### Exit Codes

- **`0`** means the check completed. Scientific conflicts and blocked or
  unresolved findings are valid outcomes. For example, a missing Lean sidecar
  can yield `blocked missing_asset` in a live run. A completed `diff` exits
  with `0` even when it finds changes. A reproduced attempt also exits with `0`.
- **`1`** means a completed `check` or `audit` matched a repeatable
  `--deny <filter>` condition, or a completed `replay` produced a different body.
- **`2`** means an input or validation error. Examples include a missing
  `.plumb` entry or declared data file, malformed data, failed expectations
  during `validate`, a missing or stale pin under `--locked`, a tampered or
  unpinned local referee, and an existing `--out` attempt without `--force`.
- **`3`** means an internal or I/O execution error.

Dense covariance checks can reuse an authenticated positive-definiteness certificate in your private cache, recording reused certificate keys in `certificate_memo_hits`. Repeated `plumb audit` runs with unchanged inputs, witness/fix files, lockfiles, flags, and Plumb build ID can also reuse an authenticated cached audit result to skip redundant consistency searches while emitting a deterministic receipt and report. Plumb also caches the checked claims and fits of each imported module. Editing comments, layout or the checks of the file you run reuses them, any other change checks them again, and cached results never change a verdict, receipt or report. Use `--no-cache` with `check`, `audit`, `goals`, `axioms`, `parity`, or `validate` to force a fresh uncached evaluation. Set `PLUMB_CACHE_DIR` to choose an owner-only cache directory outside the workspace, and use `plumb cache status` or `plumb cache clean` to inspect or clear it.

To time a study from an empty result cache while offline, set `PLUMB_RESULT_CACHE_DIR` to a new private directory outside the workspace. This redirects cached evaluations and `plumb cache` commands. Verified data stay in `PLUMB_CACHE_DIR` or the default cache. Subsequent checks can reuse results from the new directory. Use `--no-cache` to disable reuse on every check.

Standard-library `.plumb` modules and `std/lock.json` ship inside the `plumb` binary, while raw standard-library data files are fetched on demand from `https://data.plumb-lang.sh/sha256/<hex>` (or any comma-separated `https://` / `file://` base listed in `PLUMB_DATA_MIRROR`) and cached under `<PLUMB_CACHE_DIR>/sha256/<hex>`. Every downloaded or cached file is verified against its exact byte length and SHA-256 pin in the embedded lockfile; a hash or length mismatch is a hard error, and plaintext `http://` mirrors are refused. Pass `--offline` (or set `PLUMB_OFFLINE=1`) to forbid network sockets: cached files and `file://` mirrors still work, and any missing data file fails with its path, hash, and the `plumb data fetch` command to populate it. To build an air-gapped mirror for an offline machine or compute cluster, run `PLUMB_CACHE_DIR=/mnt/usb/plumb-data plumb data fetch --all` and set `PLUMB_DATA_MIRROR=file:///mnt/usb/plumb-data` with `--offline`.

A successful linear fit writes its emitted views under `body.emitted`. Each
view includes named axes with roles and units, certified mean and statistical
covariance intervals, input digests, assumptions, and the minimum chi-square
of the upstream fit. A comparison uses one joint view when it needs multiple
coordinates from the same fit. Two separate projections share the fit's data
identity and would count the same evidence twice.

A factor produced using a pin also carries the upstream data identity and
assumption ledger. Its downstream chi-square measures the agreement of the
new data with the pinned estimates.

The `validity_domain` map gives exact closed bounds and units for restricted
axes. The `gaussianity_defect_bound` gives a dimensionless error enclosure
for the factor's chi-square contribution. Exact GLS factors carry
`{"lo":"0","hi":"0"}` when the view retains the required likelihood
information. A null bound means the view lacks a certificate for pinning or
comparison. When a view drops restricted design coordinates, the receipt
names them under `omitted_validity_coordinates`.
With a positive defect, the factor's mean describes the affine approximation.
